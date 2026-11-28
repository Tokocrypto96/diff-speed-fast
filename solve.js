// diff-speed-fast: a fast, dependency-free drop-in for makefun-diff 1.0.0.
//
// run(input) returns make.fun's own patch of { old, new } as one JSON string,
// byte-identical to what makefun-diff 1.0.0 returns. The rule, restated from
// the competition spec:
//
// - Lines: a text is cut after every "\n" (the only separator; "\r" is part
//   of its line); a last line with no "\n" is a line too. Two lines are equal
//   only when they are the same code units, newline or its absence included.
// - Edit script: the common prefix of lines is kept, then the common suffix
//   of the lines left; between them Myers's greedy search from the first
//   lines, which keeps on each diagonal the path reaching furthest into the
//   old text and, when a deletion and an insertion reach the same point,
//   takes the deletion's, never moves past either text's end, prunes no edge
//   diagonal, and follows every run of lines equal in both as far as it
//   goes; the first path to reach both ends is the script.
// - Patch: "makefun-diff/1 old=N new=M hunks=H deleted=D inserted=I", then
//   per hunk "@ os ol ns nl" and one line per line it covers ("=" kept,
//   "-" deleted, "+" inserted); each change run lists deletions before
//   insertions, shows up to 3 kept lines before and after it, and two runs
//   at most 6 kept lines apart share a hunk. A line ending its text with no
//   newline is written with one and followed by a line "%". Identical texts
//   are the first line alone.
//
// Speed shape (what makes this faster than the reference while returning the
// same bytes): lines are interned to small integers once, so every line
// comparison in the search is one integer compare; the Myers search runs on
// two small cache-hot rows (no object per path, no linked-list components),
// storing a checkpoint row only every 64 depths instead of copying every
// row out, and the backtrack recomputes just the triangle of rows around
// the path's diagonal from each checkpoint; each cell takes the further of
// its two candidates, the deletion on a tie, after clamping a candidate
// that is no move at all to -2, and carries the up value forward as the
// next cell's down, one row load per cell instead of two; the patch is
// built as one rope string, a line at a time.

/** The patch's first word. */
const FORMAT = 'makefun-diff/1';

/** The kept lines a hunk shows before and after each change run. */
const CONTEXT = 3;

const KEEP = 0;
const DELETE = 1;
const INSERT = 2;

/** V-slot marker for "no path on this diagonal" (a real x is always >= -1). */
const NONE = -2;

/** Line count of a text, without splitting it. */
function countLines(text) {
  if (text === '') return 0;
  let n = 0;
  let i = text.indexOf('\n');
  while (i !== -1) {
    n++;
    i = text.indexOf('\n', i + 1);
  }
  if (text.charCodeAt(text.length - 1) !== 10) n++;
  return n;
}

/**
 * A text's lines: integer ids (equal lines share one id, within and across
 * both texts of a case) plus the raw pieces for output.
 *
 * ids: Int32Array, one id per line. A line's id comes from `map`, keyed by
 * the piece itself — but a bare last line (no "\n") must never share an id
 * with a line that has one, so bare last lines take ids from `bareMap`
 * instead, as negative numbers, which can never collide with map ids (>= 0).
 * parts: the split pieces; line i is parts[i] plus "\n", except a bare last
 * line, which is parts[i] alone. n: the line count. bare: the text ends
 * with no final newline.
 */
function tokenize(text, map, bareMap) {
  if (text === '') return { ids: new Int32Array(0), parts: [], n: 0, bare: false };
  const parts = text.split('\n');
  const last = parts.length - 1;
  const bare = parts[last] !== '';
  const n = bare ? parts.length : last;
  const ids = new Int32Array(n);
  const lim = n - 1;
  for (let i = 0; i < lim; i++) {
    const s = parts[i];
    let id = map.get(s);
    if (id === undefined) {
      id = map.size;
      map.set(s, id);
    }
    ids[i] = id;
  }
  const s = parts[lim];
  if (bare) {
    let id = bareMap.get(s);
    if (id === undefined) {
      id = -(bareMap.size + 1);
      bareMap.set(s, id);
    }
    ids[lim] = id;
  } else {
    let id = map.get(s);
    if (id === undefined) {
      id = map.size;
      map.set(s, id);
    }
    ids[lim] = id;
  }
  return { ids, parts, n, bare };
}

/**
 * The edit script's runs for the middle slices a (old) and b (new), pushed
 * onto `runs` in order as [kind, count] pairs. Runs alternate between KEEP
 * and a change kind, except that two change runs of different kinds may sit
 * next to each other when no line is kept between them.
 *
 * The forward search keeps only two rows: the previous depth's furthest-x
 * row and the one being built, both small Int32Arrays indexed by diagonal
 * (diagonal k lives at slot OFF + k, OFF = N + M + 1), so the hot loop works
 * on cache-hot arrays. Each depth's cell takes the further of its two
 * candidates (a deletion's x, or an insertion's), the deletion on a tie,
 * after clamping a candidate that is no move at all to -2; the two slots
 * just outside the previous row are pre-filled with -2, so the edge
 * diagonals need no guard. Instead of copying every finished row out for
 * the backtrack (one allocation per depth, the old cost), it stores a
 * checkpoint row every CKPT depths; the backtrack then walks down one
 * segment at a time, recomputing just the triangle of rows around the
 * path's diagonal from the segment's checkpoint row: a segment of height h
 * costs h*h cells, so the whole backtrack costs about D*CKPT cells against
 * the forward search's D*D/2. Every recomputed value is the forward
 * search's own value (a row's cone only ever reads the cone of the row
 * below it, and diagonals outside a checkpoint row's own range have no
 * path, NONE), so the script is the same first path the forward search
 * reaches both ends with.
 */
const CKPT = 64;

function diffMiddle(a, b, runs) {
  const N = a.length;
  const M = b.length;
  if (N === 0) {
    if (M > 0) runs.push([INSERT, M]);
    return;
  }
  if (M === 0) {
    runs.push([DELETE, N]);
    return;
  }

  const OFF = N + M + 1;
  const W = 2 * OFF + 1;
  let prv = new Int32Array(W);
  let cur = new Int32Array(W);
  // ckpt[j] is the row at depth j*CKPT, diagonal k at index k + j*CKPT.
  const ckpt = [];

  // Depth 0: the snake from (-1, -1) along diagonal 0.
  let x = -1;
  let y = -1;
  while (x + 1 < N && y + 1 < M && a[x + 1] === b[y + 1]) {
    x++;
    y++;
  }
  prv[OFF] = x;
  ckpt.push(new Int32Array([x]));
  let D = -1;
  let endK = 0;
  if (x + 1 >= N && y + 1 >= M) {
    D = 0;
  }

  for (let d = 1; D < 0; d++) {
    const base = OFF - d;
    prv[base - 1] = NONE;
    prv[base + 2 * d + 1] = NONE;
    // down(k+2) is V(k+1), the up of this cell: carry it forward, one load
    // per cell instead of two.
    let down = prv[base - 1];
    for (let k = -d, ipU = base + 1, ic = base; k <= d; k += 2, ipU += 2, ic += 2) {
      const up = prv[ipU];
      const td = down + 1;
      const xd = td >= 0 && td < N ? td : -2;
      const xi = up >= -1 && up - k < M ? up : -2;
      if (xd === -2 && xi === -2) {
        cur[ic] = NONE;
      } else {
        const xx = xd >= xi ? xd : xi;
        let x1 = xx + 1;
        let y1 = xx - k + 1;
        while (x1 < N && y1 < M && a[x1] === b[y1]) {
          x1++;
          y1++;
        }
        cur[ic] = x1 - 1;
        if (x1 >= N && y1 >= M) {
          D = d;
          endK = k;
          break;
        }
      }
      down = up;
    }
    if (d % CKPT === 0) ckpt.push(cur.slice(base, base + 2 * d + 1));
    const t = prv;
    prv = cur;
    cur = t;
  }

  // Backtrack from the end point (N-1, M-1) on diagonal endK at depth D,
  // one checkpoint segment at a time, collecting runs in reverse.
  // Triangle scratch: row r (r depths below the segment top) holds 2r+1
  // slots at offset r*r, diagonal k at r*r + (k - (kTop - r)) / 2.
  const tri = new Int32Array(CKPT * CKPT + 2 * CKPT + 1);
  const rev = [];
  const pushRev = (kind, count) => {
    const last = rev[rev.length - 1];
    if (last !== undefined && last[0] === kind) last[1] += count;
    else rev.push([kind, count]);
  };
  x = N - 1;
  y = M - 1;
  let k = endK;
  let dTop = D;
  while (dTop > 0) {
    const d0 = Math.floor((dTop - 1) / CKPT) * CKPT;
    const R = dTop - d0;
    const kTop = k;
    // Copy the checkpoint row's cone into triangle row R; diagonals outside
    // the checkpoint row's own range [-d0, d0] have no path: NONE.
    const crow = ckpt[d0 / CKPT];
    for (let s = 0, kk = kTop - R; kk <= kTop + R; kk += 2, s++) {
      tri[R * R + s] = kk >= -d0 && kk <= d0 ? crow[kk + d0] : NONE;
    }
    // Recompute rows R-1 down to 0 (depths d0+1 to dTop) inside the cone.
    for (let r = R - 1; r >= 0; r--) {
      const upBase = (r + 1) * (r + 1);
      const upLo = kTop - (r + 1);
      const base = r * r;
      let down = tri[upBase + (kTop - r - 1 - upLo) / 2];
      for (let s = 0, kk = kTop - r, iu = upBase + 1; kk <= kTop + r; kk += 2, s++, iu++) {
        const up = tri[iu];
        const td = down + 1;
        const xd = td >= 0 && td < N ? td : -2;
        const xi = up >= -1 && up - kk < M ? up : -2;
        if (xd === -2 && xi === -2) {
          tri[base + s] = NONE;
        } else {
          const xx = xd >= xi ? xd : xi;
          let x1 = xx + 1;
          let y1 = xx - kk + 1;
          while (x1 < N && y1 < M && a[x1] === b[y1]) {
            x1++;
            y1++;
          }
          tri[base + s] = x1 - 1;
        }
        down = up;
      }
    }
    // Backtrack through this segment: depths dTop down to d0+1.
    for (let d = dTop; d > d0; d--) {
      const r = dTop - d;
      const pBase = (r + 1) * (r + 1);
      const pLo = kTop - (r + 1);
      const down = k === -d ? NONE : tri[pBase + (k - 1 - pLo) / 2];
      const up = k === d ? NONE : tri[pBase + (k + 1 - pLo) / 2];
      const canDel = down !== NONE && down + 1 < N;
      const canIns = up !== NONE && up - k < M;
      let del;
      let px;
      let snakeFrom;
      if (canDel && (!canIns || down + 1 >= up)) {
        del = true;
        px = down;
        snakeFrom = down + 1;
      } else {
        del = false;
        px = up;
        snakeFrom = up;
      }
      const snake = x - snakeFrom;
      if (snake > 0) pushRev(KEEP, snake);
      pushRev(del ? DELETE : INSERT, 1);
      x = px;
      y = px - (del ? k - 1 : k + 1);
      k = del ? k - 1 : k + 1;
    }
    dTop = d0;
  }
  // The depth-0 snake, from (-1, -1) to the point the loop left behind.
  if (x + 1 > 0) pushRev(KEEP, x + 1);
  for (let i = rev.length - 1; i >= 0; i--) runs.push(rev[i]);
}

/** The patch for runs over the tokenized texts A (old) and B (new). */
function buildPatch(runs, A, B) {
  const n = A.n;
  const m = B.n;

  // The change runs: each a stretch of deletions and insertions between two
  // kept lines, at old line o and new line p.
  const changes = [];
  let o = 0;
  let p = 0;
  let deleted = 0;
  let inserted = 0;
  for (const r of runs) {
    const kind = r[0];
    const count = r[1];
    if (kind === KEEP) {
      o += count;
      p += count;
      continue;
    }
    let c = changes[changes.length - 1];
    if (c === undefined || c.o + c.dels !== o || c.p + c.ins !== p) {
      c = { o, p, dels: 0, ins: 0 };
      changes.push(c);
    }
    if (kind === DELETE) {
      c.dels += count;
      o += count;
      deleted += count;
    } else {
      c.ins += count;
      p += count;
      inserted += count;
    }
  }

  // The hunks: change runs at most 2 * CONTEXT kept lines apart share one.
  const hunks = [];
  for (const c of changes) {
    const h = hunks[hunks.length - 1];
    const prev = h !== undefined ? h[h.length - 1] : undefined;
    if (prev !== undefined && c.o - (prev.o + prev.dels) <= 2 * CONTEXT) h.push(c);
    else hunks.push([c]);
  }

  // One rope string: a line is its op, the line, a newline, and "%" on a
  // line of its own when it had none.
  const line = (op, parts, i, nn, bare) => {
    if (i === nn - 1 && bare) return op + parts[i] + '\n%\n';
    return op + parts[i] + '\n';
  };
  let out = `${FORMAT} old=${n} new=${m} hunks=${hunks.length} deleted=${deleted} inserted=${inserted}\n`;
  for (const h of hunks) {
    const first = h[0];
    const last = h[h.length - 1];
    const oldStart = Math.max(0, first.o - CONTEXT);
    const newStart = first.p - (first.o - oldStart);
    const after = Math.min(CONTEXT, n - (last.o + last.dels));
    const oldEnd = last.o + last.dels + after;
    const newEnd = last.p + last.ins + after;
    out += `@ ${oldStart + 1} ${oldEnd - oldStart} ${newStart + 1} ${newEnd - newStart}\n`;
    let at = oldStart;
    for (const c of h) {
      for (; at < c.o; at++) out += line('=', A.parts, at, n, A.bare);
      for (let i = 0; i < c.dels; i++) out += line('-', A.parts, c.o + i, n, A.bare);
      for (let i = 0; i < c.ins; i++) out += line('+', B.parts, c.p + i, m, B.bare);
      at = c.o + c.dels;
    }
    for (; at < oldEnd; at++) out += line('=', A.parts, at, n, A.bare);
  }
  return out;
}

/** makefun-diff 1.0.0's answer for one case's input. */
export function run(input) {
  const old = input.old;
  const neu = input.new;
  // Identical texts are the first line alone.
  if (old === neu) {
    const n = countLines(old);
    return `${FORMAT} old=${n} new=${n} hunks=0 deleted=0 inserted=0\n`;
  }
  const map = new Map();
  const bareMap = new Map();
  const A = tokenize(old, map, bareMap);
  const B = tokenize(neu, map, bareMap);
  const n = A.n;
  const m = B.n;
  // The common prefix, then the common suffix of what is left.
  const aIds = A.ids;
  const bIds = B.ids;
  let prefix = 0;
  while (prefix < n && prefix < m && aIds[prefix] === bIds[prefix]) prefix++;
  let suffix = 0;
  while (suffix < n - prefix && suffix < m - prefix && aIds[n - 1 - suffix] === bIds[m - 1 - suffix]) suffix++;
  const runs = [];
  if (prefix > 0) runs.push([KEEP, prefix]);
  diffMiddle(aIds.subarray(prefix, n - suffix), bIds.subarray(prefix, m - suffix), runs);
  if (suffix > 0) runs.push([KEEP, suffix]);
  return buildPatch(runs, A, B);
}
