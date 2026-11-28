// Fast line diff: run({ old, new }) returns exactly what makefun-diff 1.0.0 returns
// for the same input — the same patch string, produced by the same rule:
//
//   * a text is cut after every "\n" (the only separator); a last line with no "\n"
//     is a line too. Two lines are equal only when they are the same code units,
//     newline or its absence included.
//   * the common prefix of lines is kept, then the common suffix of the lines left;
//     between them Myers's greedy search runs from the first lines, keeping on each
//     diagonal the path reaching furthest into the old text, preferring a deletion
//     when deletion and insertion reach the same point, never moving past either
//     text's end, and following every run of equal lines as far as it goes; the
//     first path to reach both ends is the script.
//   * the patch: "makefun-diff/1 old=N new=M hunks=H deleted=D inserted=I", then
//     each hunk "@ os ol ns nl" with one line per line it covers ("=" kept,
//     "-" deleted, "+" inserted), deletions before insertions in each change run,
//     up to 3 kept lines before and after each run, runs at most 6 kept lines
//     apart sharing a hunk; a line with no trailing newline is written with one
//     and followed by a line "%". Identical texts are the first line alone.
//
// How it is fast: lines are interned to small integer ids (exact equality, no
// hashing of line contents beyond the Map's own keying, no per-line string
// building), and the search runs over Uint32/Int32 arrays with one V row per
// edit distance, backtracking from the stored rows instead of carrying a
// linked-list history on every path. Nothing is copied from the reference:
// this file was written from the rule above.
//
// Dependency-free ES module; run(input) is the only export the harness uses.

const KEEP = 0;
const DEL = 1;
const INS = 2;

/** No path stored on a diagonal. V entries are old positions (>= -1), so -2 is free. */
const NONE = -2;

/**
 * A text's lines as integer ids. `mapNL` interns lines that end with "\n"
 * (keyed by the line without its newline) and `mapNN` the one final line that
 * does not (keyed by the line itself); the two maps share one id counter, so a
 * line "abc\n" and a bare final line "abc" never share an id, and the same line
 * in both texts always does. No line string is ever built: split("\n") hands
 * back the pieces and the ids are all the search ever touches.
 */
function lineIds(text, mapNL, mapNN, counter) {
  const parts = text.split('\n');
  const last = parts.length - 1;
  // The last piece is a line only when it is not empty (the text does not end
  // in "\n"); every earlier piece is a line ending in "\n".
  const n = parts[last] === '' ? last : parts.length;
  const ids = new Int32Array(n);
  for (let i = 0; i < last && i < n; i++) {
    const p = parts[i];
    let id = mapNL.get(p);
    if (id === undefined) {
      id = counter.n++;
      mapNL.set(p, id);
    }
    ids[i] = id;
  }
  if (n > last) {
    const p = parts[last];
    let id = mapNN.get(p);
    if (id === undefined) {
      id = counter.n++;
      mapNN.set(p, id);
    }
    ids[last] = id;
  }
  return { ids, parts };
}

/** Append a run, merging with the previous one when it is of the same kind. */
function pushRun(runs, kind, count) {
  const l = runs[runs.length - 1];
  if (l !== undefined && l.kind === kind) l.count += count;
  else runs.push({ kind, count });
}

/**
 * The edit script of A into B as runs [{ kind, count }] in order, kinds KEEP /
 * DEL / INS. A and B are Int32Arrays of interned line ids. Mirrors the
 * reference search step for step: for d = 0, 1, 2, ... and each diagonal
 * k = x - y from -d to d in steps of 2, the furthest point a path of d edits
 * reaches on k is one old line past the (d-1)-point on k - 1 (a deletion) or
 * one new line past the (d-1)-point on k + 1 (an insertion), whichever lies
 * further into the old text, the deletion on a tie; a move past the end of
 * either text is no candidate; from that point the path follows every line
 * equal in both as far as it goes. The first path to reach both ends wins.
 * V rows are kept (one Int32Array per d) so the winning path is recovered by
 * walking back down the same choices.
 */
function editRuns(A, B) {
  const N = A.length;
  const M = B.length;

  // d = 0: the path from (-1, -1) following equal lines.
  let x = -1;
  let y = -1;
  while (x + 1 < N && y + 1 < M && A[x + 1] === B[y + 1]) {
    x++;
    y++;
  }
  if (x + 1 >= N && y + 1 >= M) return [];
  const Vs = [];
  const v0 = new Int32Array(1);
  v0[0] = x;
  Vs.push(v0);

  let D = -1;
  let K = 0;
  for (let d = 1; d <= N + M; d++) {
    const prev = Vs[d - 1];
    const V = new Int32Array(d + 1);
    let hit = false;
    for (let j = 0; j <= d; j++) {
      const k = 2 * j - d;
      const xRem = j - 1 >= 0 ? prev[j - 1] : NONE;
      const xAdd = j <= d - 1 ? prev[j] : NONE;
      const canRemove = xRem !== NONE && xRem + 1 < N;
      const canAdd = xAdd !== NONE && xAdd - k < M;
      if (!canRemove && !canAdd) {
        V[j] = NONE;
        continue;
      }
      // The deletion's reach is one old line past its path; the insertion's is
      // its path's old position; the deletion wins a tie.
      const byDel = canRemove ? xRem + 1 : NONE;
      const byIns = canAdd ? xAdd : NONE;
      let xx;
      let yy;
      if (byDel >= byIns) {
        xx = xRem + 1;
        yy = xx - k;
      } else {
        xx = xAdd;
        yy = xx - k;
      }
      while (xx + 1 < N && yy + 1 < M && A[xx + 1] === B[yy + 1]) {
        xx++;
        yy++;
      }
      V[j] = xx;
      if (xx + 1 >= N && yy + 1 >= M) {
        D = d;
        K = k;
        hit = true;
        break;
      }
    }
    Vs.push(V);
    if (hit) break;
  }
  if (D < 0) throw new Error('diff: the search ended without reaching both ends');

  // Walk the winning path back: at each step the edit is the one the forward
  // search chose at that (d, k), and the snake after it is the kept lines
  // between the edit's landing point and the stored furthest point.
  const rev = [];
  let d = D;
  let k = K;
  let cx = Vs[D][(K + D) / 2];
  while (d > 0) {
    const prev = Vs[d - 1];
    const j = (k + d) / 2;
    const xRem = j - 1 >= 0 ? prev[j - 1] : NONE;
    const xAdd = j <= d - 1 ? prev[j] : NONE;
    const canRemove = xRem !== NONE && xRem + 1 < N;
    const canAdd = xAdd !== NONE && xAdd - k < M;
    const byDel = canRemove ? xRem + 1 : NONE;
    const byIns = canAdd ? xAdd : NONE;
    let kind;
    let xEdit;
    let xPrev;
    if (byDel >= byIns) {
      kind = DEL;
      xEdit = xRem + 1;
      xPrev = xRem;
      k = k - 1;
    } else {
      kind = INS;
      xEdit = xAdd;
      xPrev = xAdd;
      k = k + 1;
    }
    const snake = cx - xEdit;
    if (snake > 0) pushRun(rev, KEEP, snake);
    pushRun(rev, kind, 1);
    cx = xPrev;
    d--;
  }
  if (cx + 1 > 0) pushRun(rev, KEEP, cx + 1);
  rev.reverse();
  return rev;
}

/** A line as the patch writes it: its op, the line, a newline, and "%" on a line
 *  of its own when the line had no newline. `parts` is the text's split("\n");
 *  line i is a middle line (it ends in "\n") exactly when i < parts.length - 1. */
function pushWritten(out, op, parts, i) {
  if (i < parts.length - 1) out.push(op + parts[i] + '\n');
  else out.push(op + parts[i] + '\n%\n');
}

/** makefun-diff 1.0.0's answer for one case's input { old, new }. */
export function run(input) {
  const counter = { n: 0 };
  const mapNL = new Map();
  const mapNN = new Map();
  const a = lineIds(input.old, mapNL, mapNN, counter);
  const b = lineIds(input.new, mapNL, mapNN, counter);
  const aIds = a.ids;
  const bIds = b.ids;
  const n = aIds.length;
  const m = bIds.length;

  // The common prefix, then the common suffix of what is left.
  let prefix = 0;
  while (prefix < n && prefix < m && aIds[prefix] === bIds[prefix]) prefix++;
  let suffix = 0;
  while (suffix < n - prefix && suffix < m - prefix && aIds[n - 1 - suffix] === bIds[m - 1 - suffix]) suffix++;

  const runs = [];
  if (prefix > 0) runs.push({ kind: KEEP, count: prefix });
  runs.push(...editRuns(aIds.subarray(prefix, n - suffix), bIds.subarray(prefix, m - suffix)));
  if (suffix > 0) runs.push({ kind: KEEP, count: suffix });

  // The change runs: each a stretch of deletions and insertions between two
  // kept lines, at old line o and new line p.
  const changes = [];
  let o = 0;
  let p = 0;
  let deleted = 0;
  let inserted = 0;
  for (const r of runs) {
    if (r.kind === KEEP) {
      o += r.count;
      p += r.count;
      continue;
    }
    let c = changes[changes.length - 1];
    if (c === undefined || c.o + c.dels !== o || c.p + c.ins !== p) {
      c = { o, p, dels: 0, ins: 0 };
      changes.push(c);
    }
    if (r.kind === DEL) {
      c.dels += r.count;
      o += r.count;
      deleted += r.count;
    } else {
      c.ins += r.count;
      p += r.count;
      inserted += r.count;
    }
  }

  // The hunks: change runs at most 2 * 3 kept lines apart share one.
  const hunks = [];
  for (const c of changes) {
    const h = hunks[hunks.length - 1];
    const prev = h !== undefined ? h[h.length - 1] : undefined;
    if (prev !== undefined && c.o - (prev.o + prev.dels) <= 2 * 3) h.push(c);
    else hunks.push([c]);
  }

  const out = [`makefun-diff/1 old=${n} new=${m} hunks=${hunks.length} deleted=${deleted} inserted=${inserted}\n`];
  for (const h of hunks) {
    const first = h[0];
    const last = h[h.length - 1];
    const oldStart = Math.max(0, first.o - 3);
    const newStart = first.p - (first.o - oldStart);
    const after = Math.min(3, n - (last.o + last.dels));
    const oldEnd = last.o + last.dels + after;
    const newEnd = last.p + last.ins + after;
    out.push(`@ ${oldStart + 1} ${oldEnd - oldStart} ${newStart + 1} ${newEnd - newStart}\n`);
    let at = oldStart;
    for (const c of h) {
      for (; at < c.o; at++) pushWritten(out, '=', a.parts, at);
      for (let i = 0; i < c.dels; i++) pushWritten(out, '-', a.parts, c.o + i);
      for (let i = 0; i < c.ins; i++) pushWritten(out, '+', b.parts, c.p + i);
      at = c.o + c.dels;
    }
    for (; at < oldEnd; at++) pushWritten(out, '=', a.parts, at);
  }
  return out.join('');
}
