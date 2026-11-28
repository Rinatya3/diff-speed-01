// solve.js — a faster drop-in for makefun-diff 1.0.0: run(input) returns make.fun's own patch of
// input { old, new }, byte-identical to makefun-diff 1.0.0's answer on every input.
//
// The rule (makefun-diff 1.0.0's header): lines are cut after every "\n" (a "\r" is part of its
// line; a last line with no "\n" is a line too); two lines are equal only as the same code units.
// The common prefix of lines is kept, then the common suffix of what is left; between them, Myers's
// greedy search from the first lines keeps on each diagonal the path reaching furthest into the old
// text, preferring the deletion when a deletion and an insertion reach the same point, never moving
// past either text's end, pruning no edge diagonal, and following every run of equal lines as far
// as it goes; the first path to reach both ends is the script. The patch: a header line
// "makefun-diff/1 old=N new=M hunks=H deleted=D inserted=I", then each hunk's "@ os ol ns nl" line
// and one line per covered line ("=" kept, "-" deleted, "+" inserted), deletions before insertions
// in each change run, up to 3 kept lines of context around a run, runs at most 6 kept lines apart
// sharing a hunk; a line ending its text with no newline is written with one and followed by "%".
//
// Speed: lines are interned to integer ids so every comparison in the search is an integer
// compare, and the search runs on Int32Array furthest-point rows with the full row history kept
// for an exact backtrack (the same furthest points, the same tie-break, the same first finishing
// diagonal), instead of one heap path object per diagonal step.
//
// v2 adds a band prune on top of the same recurrence. Let D be the middle's edit distance and
// UB any upper bound on it (here: na + nb - 2L for a common subsequence of length L found from
// unique-line anchors plus greedy matching between them). A diagonal k at level d with
// d + |k - kEnd| > UB cannot lie on the final path (the path has D <= UB edits and each edit
// moves k by one), and every furthest point the final path's backtrack reads depends only on
// non-pruned predecessors, so skipping those diagonals (treating them as unreachable) leaves
// every furthest point on the path, every tie-break, and the whole script unchanged. With
// UB close to D the band holds about UB^2/4 diagonal steps instead of D^2/2. If the band
// search ever fails to finish by UB (it cannot when UB is a true bound), the full search runs.

const FORMAT = 'makefun-diff/1';
const CONTEXT = 3;
const KEEP = '=';
const DELETE = '-';
const INSERT = '+';

/** A text's lines, each with its "\n" (the last one without, when the text does not end in one). */
function tokenize(text) {
  const lines = [];
  let start = 0;
  for (;;) {
    const idx = text.indexOf('\n', start);
    if (idx === -1) break;
    lines.push(text.slice(start, idx + 1));
    start = idx + 1;
  }
  if (start < text.length) lines.push(text.slice(start));
  return lines;
}

/**
 * The runs of the edit script of A into B (line-id arrays): [{ kind, count }] in order.
 * Myers's greedy search exactly as makefun-diff 1.0.0 runs it (see the header), on furthest-point
 * rows: hist[d][j] is the furthest old position (last old line consumed, -1 for none) reached on
 * diagonal k = -d + 2j with d edits, after following its snake. -2 marks a diagonal no path of
 * d edits reaches without passing a text's end. Only diagonal k = na - nb can reach both ends
 * (x = na - 1 and y = x - k = nb - 1), so the finishing test is made there alone.
 */
function editRuns(A, B) {
  const na = A.length;
  const nb = B.length;
  const naM1 = na - 1;
  const nbM1 = nb - 1;
  const kEnd = na - nb;
  const UNREACH = -2;
  const hist = [];
  // d = 0, diagonal 0: the snake from before both first lines.
  let x = -1;
  let y = -1;
  const lim0 = Math.min(naM1, nbM1);
  while (x < lim0 && A[x + 1] === B[y + 1]) {
    x++;
    y++;
  }
  hist.push(Int32Array.of(x));
  let endD = -1;
  let endK = 0;
  if (x >= naM1 && y >= nbM1) {
    endD = 0;
  } else {
    const maxEdit = na + nb;
    outer: for (let d = 1; d <= maxEdit; d++) {
      const prev = hist[d - 1];
      const row = new Int32Array(d + 1);
      // prev[j] of one step is prev[j - 1] of the next: carry it across the row.
      let removeX = UNREACH;
      for (let j = 0, k = -d; j <= d; j++, k += 2) {
        const addX = j < d ? prev[j] : UNREACH;
        const canRemove = removeX !== UNREACH && removeX < naM1;
        const canAdd = addX !== UNREACH && addX - k < nb;
        if (!canRemove && !canAdd) {
          row[j] = UNREACH;
          removeX = addX;
          continue;
        }
        // make.fun's tie-break: the candidate further into the old text, the deletion on a tie.
        const byDeletion = canRemove ? removeX + 1 : -2;
        const byInsertion = canAdd ? addX : -2;
        let cx = byDeletion >= byInsertion ? removeX + 1 : addX;
        let cy = cx - k;
        const lim = Math.min(naM1, nbM1 + k);
        while (cx < lim && A[cx + 1] === B[cy + 1]) {
          cx++;
          cy++;
        }
        row[j] = cx;
        removeX = addX;
        if (k === kEnd && cx === naM1) {
          hist.push(row);
          endD = d;
          endK = k;
          break outer;
        }
      }
      hist.push(row);
    }
    if (endD === -1) throw new Error('makefun-diff: the search ended without reaching both ends');
  }

  // Backtrack the same choices from the finishing point: at each (d, k) the predecessor is the one
  // the forward tie-break picked, recomputed from the stored furthest points.
  const rev = []; // kind, count, kind, count, ... in reverse order
  let d = endD;
  let k = endK;
  let cx = hist[d][(k + d) >> 1];
  while (d > 0) {
    const j = (k + d) >> 1;
    const prev = hist[d - 1];
    const removeX = j >= 1 ? prev[j - 1] : UNREACH;
    const addX = j < d ? prev[j] : UNREACH;
    const canRemove = removeX !== UNREACH && removeX < naM1;
    const canAdd = addX !== UNREACH && addX - k < nb;
    const byDeletion = canRemove ? removeX + 1 : -2;
    const byInsertion = canAdd ? addX : -2;
    if (byDeletion >= byInsertion) {
      const snake = cx - (removeX + 1);
      if (snake > 0) rev.push(KEEP, snake);
      rev.push(DELETE, 1);
      cx = removeX;
      k -= 1;
    } else {
      const snake = cx - addX;
      if (snake > 0) rev.push(KEEP, snake);
      rev.push(INSERT, 1);
      cx = addX;
      k += 1;
    }
    d--;
  }
  if (cx + 1 > 0) rev.push(KEEP, cx + 1);

  const runs = [];
  for (let i = rev.length - 2; i >= 0; i -= 2) {
    const kind = rev[i];
    const count = rev[i + 1];
    const last = runs[runs.length - 1];
    if (last !== undefined && last.kind === kind) last.count += count;
    else runs.push({ kind, count });
  }
  return runs;
}

/**
 * An upper bound on the edit distance of A into B: na + nb - 2L for a common subsequence of
 * length L. The subsequence: lines occurring exactly once in each text, chained by a longest
 * increasing subsequence of their positions (the anchors), with a greedy in-order matching of
 * equal lines (lookahead 64) between consecutive anchors. Any common subsequence gives a valid
 * script of that length, so the result bounds the true distance from above.
 */
function upperBound(A, B, nIds) {
  const na = A.length;
  const nb = B.length;
  const cntA = new Int32Array(nIds);
  const cntB = new Int32Array(nIds);
  const posB = new Int32Array(nIds).fill(-1);
  for (let i = 0; i < na; i++) cntA[A[i]]++;
  for (let i = 0; i < nb; i++) {
    cntB[B[i]]++;
    posB[B[i]] = i;
  }
  const pa = [];
  const pb = [];
  for (let i = 0; i < na; i++) {
    const id = A[i];
    if (cntA[id] === 1 && cntB[id] === 1) {
      pa.push(i);
      pb.push(posB[id]);
    }
  }
  // Longest increasing subsequence of pb (strict), with parent pointers.
  const tails = [];
  const tailIdx = [];
  const parent = new Int32Array(pa.length).fill(-1);
  for (let idx = 0; idx < pa.length; idx++) {
    const x = pb[idx];
    let lo = 0;
    let hi = tails.length;
    while (lo < hi) {
      const mid = (lo + hi) >> 1;
      if (tails[mid] < x) lo = mid + 1;
      else hi = mid;
    }
    if (lo > 0) parent[idx] = tailIdx[lo - 1];
    tails[lo] = x;
    tailIdx[lo] = idx;
  }
  const anchors = [];
  if (tailIdx.length > 0) {
    let cur = tailIdx[tailIdx.length - 1];
    while (cur !== -1) {
      anchors.push(cur);
      cur = parent[cur];
    }
    anchors.reverse();
  }
  let L = anchors.length;
  let prevA = -1;
  let prevB = -1;
  const W = 64;
  // Greedy common subsequence of A[a0..a1) and B[b0..b1): match equal lines in order,
  // skipping ahead up to W lines on either side to find the next match.
  const seg = (a0, a1, b0, b1) => {
    let i = a0;
    let j = b0;
    let c = 0;
    while (i < a1 && j < b1) {
      if (A[i] === B[j]) {
        c++;
        i++;
        j++;
        continue;
      }
      let di = 0;
      let dj = 0;
      const iMax = Math.min(a1, i + W + 1);
      for (let t = i + 1; t < iMax; t++) {
        if (A[t] === B[j]) {
          di = t - i;
          break;
        }
      }
      const jMax = Math.min(b1, j + W + 1);
      for (let t = j + 1; t < jMax; t++) {
        if (A[i] === B[t]) {
          dj = t - j;
          break;
        }
      }
      if (di && (!dj || di <= dj)) i += di;
      else if (dj) j += dj;
      else if (a1 - i > b1 - j) i++;
      else j++;
    }
    return c;
  };
  for (const ai of anchors) {
    const x = pa[ai];
    const y = pb[ai];
    L += seg(prevA + 1, x, prevB + 1, y);
    prevA = x;
    prevB = y;
  }
  L += seg(prevA + 1, na, prevB + 1, nb);
  return na + nb - 2 * L;
}

/**
 * editRuns with the band prune (see the header): only diagonals k with d + |k - kEnd| <= UB are
 * computed; pruned predecessors read as unreachable. Rows are stored contiguously in one buffer
 * (rowOff[d], rowKLo[d] locate row d's first diagonal). Returns the runs, or null when the
 * finish was not reached by d = UB (UB was not a true bound; the caller runs the full search).
 */
function editRunsBand(A, B, UB) {
  const na = A.length;
  const nb = B.length;
  const naM1 = na - 1;
  const nbM1 = nb - 1;
  const kEnd = na - nb;
  const UNREACH = -2;
  let cap = Math.max(1024, ((UB + 2) * (UB + 2)) >> 2);
  let buf = new Int32Array(cap);
  const rowOff = [];
  const rowKLo = [];
  let used = 0;
  const ensure = (extra) => {
    if (used + extra > cap) {
      let ncap = cap * 2;
      while (used + extra > ncap) ncap *= 2;
      const grown = new Int32Array(ncap);
      grown.set(buf.subarray(0, used));
      buf = grown;
      cap = ncap;
    }
  };
  // d = 0, diagonal 0: the snake from before both first lines.
  let x = -1;
  let y = -1;
  const lim0 = Math.min(naM1, nbM1);
  while (x < lim0 && A[x + 1] === B[y + 1]) {
    x++;
    y++;
  }
  ensure(1);
  rowOff.push(used);
  rowKLo.push(0);
  buf[used++] = x;
  let endD = -1;
  let endK = 0;
  if (x >= naM1 && y >= nbM1) {
    endD = 0;
  } else {
    outer: for (let d = 1; d <= UB; d++) {
      let kLo = Math.max(-d, kEnd - (UB - d));
      let kHi = Math.min(d, kEnd + (UB - d));
      if ((kLo + d) & 1) kLo++;
      if ((kHi + d) & 1) kHi--;
      const w = ((kHi - kLo) >> 1) + 1;
      if (w <= 0) return null;
      ensure(w);
      const off = used;
      used += w;
      rowOff.push(off);
      rowKLo.push(kLo);
      const prevOff = rowOff[d - 1];
      const prevKLo = rowKLo[d - 1];
      const prevW = off - prevOff;
      // Index in the previous row of diagonal k - 1 for this row's first diagonal; both
      // predecessor indices step by one per diagonal, and the deletion source carries over.
      let delIdx = (kLo - 1 - prevKLo) >> 1;
      let removeX = delIdx >= 0 && delIdx < prevW ? buf[prevOff + delIdx] : UNREACH;
      for (let j = 0, k = kLo; j < w; j++, k += 2) {
        const addIdx = delIdx + 1;
        const addX = addIdx >= 0 && addIdx < prevW ? buf[prevOff + addIdx] : UNREACH;
        const canRemove = removeX !== UNREACH && removeX < naM1;
        const canAdd = addX !== UNREACH && addX - k < nb;
        if (!canRemove && !canAdd) {
          buf[off + j] = UNREACH;
          removeX = addX;
          delIdx++;
          continue;
        }
        // make.fun's tie-break: the candidate further into the old text, the deletion on a tie.
        const byDeletion = canRemove ? removeX + 1 : -2;
        const byInsertion = canAdd ? addX : -2;
        let cx = byDeletion >= byInsertion ? removeX + 1 : addX;
        let cy = cx - k;
        const lim = Math.min(naM1, nbM1 + k);
        while (cx < lim && A[cx + 1] === B[cy + 1]) {
          cx++;
          cy++;
        }
        buf[off + j] = cx;
        removeX = addX;
        delIdx++;
        if (k === kEnd && cx === naM1) {
          endD = d;
          endK = k;
          break outer;
        }
      }
    }
    if (endD === -1) return null;
  }

  // Backtrack the same choices from the finishing point (see editRuns).
  const rev = [];
  let d = endD;
  let k = endK;
  let cx = buf[rowOff[d] + ((k - rowKLo[d]) >> 1)];
  while (d > 0) {
    const prevOff = rowOff[d - 1];
    const prevKLo = rowKLo[d - 1];
    const prevW = rowOff[d] - prevOff;
    const delIdx = (k - 1 - prevKLo) >> 1;
    const addIdx = delIdx + 1;
    const removeX = delIdx >= 0 && delIdx < prevW ? buf[prevOff + delIdx] : UNREACH;
    const addX = addIdx >= 0 && addIdx < prevW ? buf[prevOff + addIdx] : UNREACH;
    const canRemove = removeX !== UNREACH && removeX < naM1;
    const canAdd = addX !== UNREACH && addX - k < nb;
    const byDeletion = canRemove ? removeX + 1 : -2;
    const byInsertion = canAdd ? addX : -2;
    if (byDeletion >= byInsertion) {
      const snake = cx - (removeX + 1);
      if (snake > 0) rev.push(KEEP, snake);
      rev.push(DELETE, 1);
      cx = removeX;
      k -= 1;
    } else {
      const snake = cx - addX;
      if (snake > 0) rev.push(KEEP, snake);
      rev.push(INSERT, 1);
      cx = addX;
      k += 1;
    }
    d--;
  }
  if (cx + 1 > 0) rev.push(KEEP, cx + 1);

  const runs = [];
  for (let i = rev.length - 2; i >= 0; i -= 2) {
    const kind = rev[i];
    const count = rev[i + 1];
    const last = runs[runs.length - 1];
    if (last !== undefined && last.kind === kind) last.count += count;
    else runs.push({ kind, count });
  }
  return runs;
}

/** make.fun's own patch of input.old into input.new (the header). */
export function run(input) {
  if (input === null || typeof input !== 'object' || typeof input.old !== 'string' || typeof input.new !== 'string') {
    throw new TypeError('makefun-diff: the input is { old, new }, two strings');
  }
  const a = tokenize(input.old);
  const b = tokenize(input.new);
  const n = a.length;
  const m = b.length;
  // Intern the lines: equal lines share an id, so the search compares integers.
  const ids = new Map();
  const A = new Int32Array(n);
  const B = new Int32Array(m);
  for (let i = 0; i < n; i++) {
    let id = ids.get(a[i]);
    if (id === undefined) {
      id = ids.size;
      ids.set(a[i], id);
    }
    A[i] = id;
  }
  for (let i = 0; i < m; i++) {
    let id = ids.get(b[i]);
    if (id === undefined) {
      id = ids.size;
      ids.set(b[i], id);
    }
    B[i] = id;
  }
  // The common prefix, then the common suffix of what is left.
  let prefix = 0;
  while (prefix < n && prefix < m && A[prefix] === B[prefix]) prefix++;
  let suffix = 0;
  while (suffix < n - prefix && suffix < m - prefix && A[n - 1 - suffix] === B[m - 1 - suffix]) suffix++;
  const midA = A.slice(prefix, n - suffix);
  const midB = B.slice(prefix, m - suffix);
  // The band search when the middle is large enough to repay the bound's cost; the full
  // search otherwise, and whenever the band search reports the bound was not a bound.
  let midRuns = null;
  if (midA.length > 0 && midB.length > 0 && midA.length + midB.length >= 256) {
    const UB = upperBound(midA, midB, ids.size);
    if (UB < midA.length + midB.length) midRuns = editRunsBand(midA, midB, UB);
  }
  if (midRuns === null) midRuns = editRuns(midA, midB);
  const runs = [];
  if (prefix > 0) runs.push({ kind: KEEP, count: prefix });
  for (const r of midRuns) runs.push(r);
  if (suffix > 0) runs.push({ kind: KEEP, count: suffix });

  // The change runs: each a stretch of deletions and insertions between two kept lines, at old line o and new line p.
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
    if (r.kind === DELETE) {
      c.dels += r.count;
      o += r.count;
      deleted += r.count;
    } else {
      c.ins += r.count;
      p += r.count;
      inserted += r.count;
    }
  }

  // The hunks: change runs at most 2 * CONTEXT kept lines apart share one.
  const hunks = [];
  for (const c of changes) {
    const h = hunks[hunks.length - 1];
    const prev = h === undefined ? undefined : h[h.length - 1];
    if (prev !== undefined && c.o - (prev.o + prev.dels) <= 2 * CONTEXT) h.push(c);
    else hunks.push([c]);
  }
  // Only a text's last line can end without a newline; it is written with one and followed by "%".
  const aBare = n > 0 && !a[n - 1].endsWith('\n') ? n - 1 : -1;
  const bBare = m > 0 && !b[m - 1].endsWith('\n') ? m - 1 : -1;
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
      for (; at < c.o; at++) out.push(at === aBare ? `=${a[at]}\n%\n` : `=${a[at]}`);
      for (let i = 0; i < c.dels; i++) {
        const idx = c.o + i;
        out.push(idx === aBare ? `-${a[idx]}\n%\n` : `-${a[idx]}`);
      }
      for (let i = 0; i < c.ins; i++) {
        const idx = c.p + i;
        out.push(idx === bBare ? `+${b[idx]}\n%\n` : `+${b[idx]}`);
      }
      at = c.o + c.dels;
    }
    for (; at < oldEnd; at++) out.push(at === aBare ? `=${a[at]}\n%\n` : `=${a[at]}`);
  }
  return out.join('');
}
