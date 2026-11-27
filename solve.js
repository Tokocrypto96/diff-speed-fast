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
// each finished row copied out for the backtrack; each cell takes the
// further of its two candidates, the deletion on a tie, after clamping a
// candidate that is no move at all to -2; the patch is built by pushing bare
// pieces into one array and joining once.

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
 * diagonals need no guard. Each finished row is copied out into `rows` (row
 * d holds 2d+1 slots, diagonal k at index k + d), and the backtrack replays
 * the exact choices the forward search made, so the script is the first
 * path the forward search reaches both ends with.
 */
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
  const rows = [];

  // Depth 0: the snake from (-1, -1) along diagonal 0.
  let x = -1;
  let y = -1;
  while (x + 1 < N && y + 1 < M && a[x + 1] === b[y + 1]) {
    x++;
    y++;
  }
  prv[OFF] = x;
  rows.push(new Int32Array([x]));
  let D = -1;
  let endK = 0;
  if (x + 1 >= N && y + 1 >= M) {
    D = 0;
  }

  for (let d = 1; D < 0; d++) {
    const base = OFF - d;
    prv[base - 1] = NONE;
    prv[base + 2 * d + 1] = NONE;
    let ipD = base - 1;
    let ipU = base + 1;
    let ic = base;
    for (let k = -d; k <= d; k += 2, ipD += 2, ipU += 2, ic += 2) {
      const down = prv[ipD];
      const up = prv[ipU];
      const td = down + 1;
      const xd = td >= 0 && td < N ? td : -2;
      const xi = up >= -1 && up - k < M ? up : -2;
      if (xd === -2 && xi === -2) {
        cur[ic] = NONE;
        continue;
      }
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
    rows.push(cur.slice(base, base + 2 * d + 1));
    const t = prv;
    prv = cur;
    cur = t;
  }

  // Backtrack from the end point (N-1, M-1) on diagonal endK at depth D,
  // collecting runs in reverse, then flip them into order.
  const rev = [];
  const pushRev = (kind, count) => {
    const last = rev[rev.length - 1];
    if (last !== undefined && last[0] === kind) last[1] += count;
    else rev.push([kind, count]);
  };
  x = N - 1;
  y = M - 1;
  let k = endK;
  for (let d = D; d >= 1; d--) {
    const row = rows[d - 1];
    const down = k === -d ? NONE : row[k + d - 2];
    const up = k === d ? NONE : row[k + d];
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
  // The depth-0 snake, from (-1, -1) to the point the loop left behind.
  if (x + 1 > 0) pushRev(KEEP, x + 1);
  for (let i = rev.length - 1; i >= 0; i--) runs.push(rev[i]);
}

/** One output line: its op, the line, a newline, and "%" on a line of its own when it had none. */
function pushLine(out, op, parts, i, n, bare) {
  out.push(op);
  if (i === n - 1 && bare) out.push(parts[i], '\n%\n');
  else out.push(parts[i], '\n');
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

  const out = [`${FORMAT} old=${n} new=${m} hunks=${hunks.length} deleted=${deleted} inserted=${inserted}\n`];
  for (const h of hunks) {
    const first = h[0];
    const last = h[h.length - 1];
    const oldStart = Math.max(0, first.o - CONTEXT);
    const newStart = first.p - (first.o - oldStart);
    const after = Math.min(CONTEXT, n - (last.o + last.dels));
    const oldEnd = last.o + last.dels + after;
    const newEnd = last.p + last.ins + after;
    out.push(`@ ${oldStart + 1} ${oldEnd - oldStart} ${newStart + 1} ${newEnd - newStart}\n`);
    let at = oldStart;
    for (const c of h) {
      for (; at < c.o; at++) pushLine(out, '=', A.parts, at, n, A.bare);
      for (let i = 0; i < c.dels; i++) pushLine(out, '-', A.parts, c.o + i, n, A.bare);
      for (let i = 0; i < c.ins; i++) pushLine(out, '+', B.parts, c.p + i, m, B.bare);
      at = c.o + c.dels;
    }
    for (; at < oldEnd; at++) pushLine(out, '=', A.parts, at, n, A.bare);
  }
  return out.join('');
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
