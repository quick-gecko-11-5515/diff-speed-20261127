// Fast drop-in replacement for makefun-diff 1.0.0 with byte-identical output.
// Algorithm:
//   1. Line tokenization without per-line "\n" string reallocation + common prefix/suffix trim.
//   2. Integer line interning with unique-line alignment resync (~90% Map lookup bypass on new).
//   3. Exact valid upper bound U >= D via Patience LIS on unique-in-both lines + small-gap Myers.
//   4. Proven-exact consistent lower-bound pruning (onlyA/onlyB + diamond |k-delta| <= U-d):
//      - Pruning checked BEFORE snakes (rA2/rB2 are invariant along snakes).
//      - Sentinel-terminated snake loop (A[N] = -1, B[M] = -2).
//      - Single-load carried V scan, bit-mask trace packing, goal check lifted out of inner loop.
//   5. Single-loop monomorphic helpers + reused scratch buffers (fully overwritten per call;
//      zero cross-case caching) to minimize V8 deopts, compilation CPU, and GC pauses.

const FORMAT = 'makefun-diff/1';
const CONTEXT = 3;
const DEAD = -1073741823; // -0x3fffffff: negative sentinel safe for unsigned range checks

// Reusable scratch buffers (completely overwritten/reset on every run() call).
let lineCap = 40960;
let aBuf = new Int32Array(lineCap);
let bBuf = new Int32Array(lineCap);
let rA2Buf = new Int32Array(lineCap);
let rB2Buf = new Int32Array(lineCap);
let prevABuf = new Int32Array(lineCap);

let idCap = 40960;
let cntABuf = new Int32Array(idCap);
let cntBBuf = new Int32Array(idCap);
let posABuf = new Int32Array(idCap);
let posBBuf = new Int32Array(idCap);
let tailsBuf = new Int32Array(idCap);
let tailIdxBuf = new Int32Array(idCap);
let ancABuf = new Int32Array(idCap);
let ancBBuf = new Int32Array(idCap);

let vBuf = new Int32Array(16384);
let rowLoBuf = new Int32Array(4096);
let rowWordBuf = new Int32Array(4096);
let traceBits = new Uint32Array(131072);
let opsBuf = new Uint8Array(4096);

let chCap = 4096;
let chOBuf = new Int32Array(chCap);
let chPBuf = new Int32Array(chCap);
let chDBuf = new Int32Array(chCap);
let chIBuf = new Int32Array(chCap);
let hunkStartBuf = new Int32Array(chCap);
let hunkEndBuf = new Int32Array(chCap);

const gapV = new Int32Array(131);

function ensureLines(need) {
  if (lineCap < need) {
    while (lineCap < need) lineCap <<= 1;
    aBuf = new Int32Array(lineCap);
    bBuf = new Int32Array(lineCap);
    rA2Buf = new Int32Array(lineCap);
    rB2Buf = new Int32Array(lineCap);
    prevABuf = new Int32Array(lineCap);
  }
}

function ensureIds(need) {
  if (idCap < need) {
    while (idCap < need) idCap <<= 1;
    cntABuf = new Int32Array(idCap);
    cntBBuf = new Int32Array(idCap);
    posABuf = new Int32Array(idCap);
    posBBuf = new Int32Array(idCap);
    tailsBuf = new Int32Array(idCap);
    tailIdxBuf = new Int32Array(idCap);
    ancABuf = new Int32Array(idCap);
    ancBBuf = new Int32Array(idCap);
  }
}

function ensureV(size) {
  if (vBuf.length < size) {
    let n = vBuf.length;
    while (n < size) n <<= 1;
    vBuf = new Int32Array(n);
  }
  return vBuf;
}

function ensureRows(dMax) {
  const need = dMax + 4;
  if (rowLoBuf.length < need) {
    let n = rowLoBuf.length;
    while (n < need) n <<= 1;
    rowLoBuf = new Int32Array(n);
    rowWordBuf = new Int32Array(n);
    opsBuf = new Uint8Array(n);
  }
}

function ensureTraceWords(words) {
  if (traceBits.length < words) {
    let n = traceBits.length;
    while (n < words) n <<= 1;
    const next = new Uint32Array(n);
    next.set(traceBits);
    traceBits = next;
  }
}

function ensureChanges(need) {
  if (chCap < need) {
    while (chCap < need) chCap <<= 1;
    chOBuf = new Int32Array(chCap);
    chPBuf = new Int32Array(chCap);
    chDBuf = new Int32Array(chCap);
    chIBuf = new Int32Array(chCap);
    hunkStartBuf = new Int32Array(chCap);
    hunkEndBuf = new Int32Array(chCap);
  }
}

function internOld(aStr, prefix, aEnd, map) {
  const A = aBuf;
  const cntA = cntABuf;
  const cntB = cntBBuf;
  const posA = posABuf;
  let nextId = 0;
  let prevS = '';
  let prevId = -1;

  for (let i = 0; i < aEnd; i++) {
    const s = aStr[prefix + i];
    let id;
    if (prevId >= 0 && s === prevS) {
      id = prevId;
      cntA[id]++;
      posA[id] = -1;
    } else {
      id = map.get(s);
      if (id === undefined) {
        id = nextId++;
        map.set(s, id);
        cntA[id] = 1;
        cntB[id] = 0;
        posA[id] = i;
      } else {
        cntA[id]++;
        posA[id] = -1;
      }
      prevS = s;
      prevId = id;
    }
    A[i] = id;
  }
  return nextId;
}

function internNew(aStr, bStr, prefix, aEnd, bEnd, map, nextId) {
  const A = aBuf;
  const B = bBuf;
  const cntA = cntABuf;
  const cntB = cntBBuf;
  const posA = posABuf;
  let ai = 0;

  for (let j = 0; j < bEnd; j++) {
    const s = bStr[prefix + j];
    if (ai < aEnd && s === aStr[prefix + ai]) {
      const id = A[ai++];
      B[j] = id;
      cntB[id]++;
      continue;
    }
    if (ai + 1 < aEnd && s === aStr[prefix + ai + 1]) {
      const id = A[ai + 1];
      ai += 2;
      B[j] = id;
      cntB[id]++;
      continue;
    }
    let id = map.get(s);
    if (id === undefined) {
      id = nextId++;
      map.set(s, id);
      cntA[id] = 0;
      cntB[id] = 1;
      posA[id] = -1;
      if (ai < aEnd) ai++;
    } else {
      cntB[id]++;
      const pa = posA[id];
      if (pa >= 0) ai = pa + 1;
    }
    B[j] = id;
  }
  return nextId;
}

function internMiddle(aStr, bStr, prefix, N, M, aMidBare, bMidBare, n, m) {
  ensureLines((N > M ? N : M) + 2);
  ensureIds(N + M + 4);
  const map = new Map();
  const aEnd = aMidBare ? N - 1 : N;
  const bEnd = bMidBare ? M - 1 : M;

  let nextId = internOld(aStr, prefix, aEnd, map);
  nextId = internNew(aStr, bStr, prefix, aEnd, bEnd, map, nextId);

  const A = aBuf;
  const B = bBuf;
  const cntA = cntABuf;
  const cntB = cntBBuf;
  if (aMidBare && bMidBare) {
    if (aStr[n - 1] === bStr[m - 1]) {
      const id = nextId++;
      A[N - 1] = id;
      B[M - 1] = id;
      cntA[id] = 1;
      cntB[id] = 1;
    } else {
      const idA = nextId++;
      A[N - 1] = idA;
      cntA[idA] = 1;
      cntB[idA] = 0;
      const idB = nextId++;
      B[M - 1] = idB;
      cntA[idB] = 0;
      cntB[idB] = 1;
    }
  } else if (aMidBare) {
    const idA = nextId++;
    A[N - 1] = idA;
    cntA[idA] = 1;
    cntB[idA] = 0;
  } else if (bMidBare) {
    const idB = nextId++;
    B[M - 1] = idB;
    cntA[idB] = 0;
    cntB[idB] = 1;
  }

  A[N] = -1;
  B[M] = -2;
  return nextId;
}

function smallGapDist(A, a0, aLen, B, b0, bLen, limit) {
  const maxD = aLen + bLen < limit ? aLen + bLen : limit;
  const off = maxD + 1;
  let x = 0;
  while (x < aLen && x < bLen && A[a0 + x] === B[b0 + x]) x++;
  if (x >= aLen && x >= bLen) return 0;
  gapV[off] = x;
  for (let d = 1; d <= maxD; d++) {
    for (let k = -d; k <= d; k += 2) {
      let cx;
      if (k === -d || (k !== d && gapV[off + k - 1] < gapV[off + k + 1])) {
        cx = gapV[off + k + 1];
      } else {
        cx = gapV[off + k - 1] + 1;
      }
      let cy = cx - k;
      while (cx < aLen && cy < bLen && A[a0 + cx] === B[b0 + cy]) {
        cx++;
        cy++;
      }
      gapV[off + k] = cx;
      if (cx >= aLen && cy >= bLen) return d;
    }
  }
  return aLen + bLen;
}

function buildSuffixA(N) {
  const A = aBuf;
  const cntB = cntBBuf;
  const rA2 = rA2Buf;
  let acc = 0;
  rA2[N] = 0;
  for (let i = N - 1; i >= 0; i--) {
    if (cntB[A[i]] === 0) acc += 2;
    rA2[i] = acc;
  }
}

function buildSuffixBAndUniq(M, nextId) {
  const B = bBuf;
  const cntA = cntABuf;
  const cntB = cntBBuf;
  const rB2 = rB2Buf;
  const posB = posBBuf;
  posB.fill(0, 0, nextId);
  let acc = 0;
  let uniqueCount = 0;
  rB2[M] = 0;
  for (let i = M - 1; i >= 0; i--) {
    const id = B[i];
    const ca = cntA[id];
    if (ca === 0) acc += 2;
    else if (ca === 1 && cntB[id] === 1) {
      posB[id] = i + 1;
      uniqueCount++;
    }
    rB2[i] = acc;
  }
  return uniqueCount;
}

function computePatienceLis(N) {
  const A = aBuf;
  const posB = posBBuf;
  const tails = tailsBuf;
  const tailIdxA = tailIdxBuf;
  const prevA = prevABuf;
  let lisLen = 0;

  for (let i = 0; i < N; i++) {
    const pb = posB[A[i]];
    if (pb === 0) continue;
    if (lisLen === 0 || tails[lisLen - 1] < pb) {
      prevA[i] = lisLen > 0 ? tailIdxA[lisLen - 1] : -1;
      tails[lisLen] = pb;
      tailIdxA[lisLen] = i;
      lisLen++;
    } else {
      let lo = 0;
      let hi = lisLen - 1;
      while (lo < hi) {
        const mid = (lo + hi) >>> 1;
        if (tails[mid] < pb) lo = mid + 1;
        else hi = mid;
      }
      prevA[i] = lo > 0 ? tailIdxA[lo - 1] : -1;
      tails[lo] = pb;
      tailIdxA[lo] = i;
    }
  }
  return lisLen;
}

function extractAnchors(N, M, lisLen) {
  const A = aBuf;
  const posB = posBBuf;
  const prevA = prevABuf;
  const ancA = ancABuf;
  const ancB = ancBBuf;
  ancA[0] = -1;
  ancB[0] = -1;
  ancA[lisLen + 1] = N;
  ancB[lisLen + 1] = M;
  let cur = tailIdxBuf[lisLen - 1];
  for (let k = lisLen; k >= 1; k--) {
    ancA[k] = cur;
    ancB[k] = posB[A[cur]] - 1;
    cur = prevA[cur];
  }
}

function sumGapUb(lisLen) {
  const A = aBuf;
  const B = bBuf;
  const ancA = ancABuf;
  const ancB = ancBBuf;
  let ub = 0;
  for (let k = 0; k <= lisLen; k++) {
    let ax = ancA[k] + 1;
    let ay = ancA[k + 1];
    let bx = ancB[k] + 1;
    let by = ancB[k + 1];
    while (ax < ay && bx < by && A[ax] === B[bx]) {
      ax++;
      bx++;
    }
    while (ax < ay && bx < by && A[ay - 1] === B[by - 1]) {
      ay--;
      by--;
    }
    const gA = ay - ax;
    const gB = by - bx;
    if (gA === 0) ub += gB;
    else if (gB === 0) ub += gA;
    else ub += smallGapDist(A, ax, gA, B, bx, gB, gA + gB <= 64 ? 64 : 32);
  }
  return ub;
}

function computeBounds(N, M, nextId) {
  buildSuffixA(N);
  const uniqueCount = buildSuffixBAndUniq(M, nextId);
  const maxEdit = N + M;
  if (uniqueCount === 0) return maxEdit;
  const lisLen = computePatienceLis(N);
  if (lisLen === 0) return maxEdit;
  extractAnchors(N, M, lisLen);
  const ub = sumGapUb(lisLen);
  return ub < maxEdit ? ub : maxEdit;
}

let resD = 0;
let resLastOp = 0;
let resEndK = 0;
let resX0 = 0;
let rowNextLo = 0;
let rowNextHi = 0;
let rowWordEnd = 0;

// Tight single-loop row scanner:
// - Carried vr = va (1 V load/cell)
// - Unsigned single-instruction bounds checks for deletion & insertion
// - Pruning BEFORE snake (rA2/rB2 invariant on snakes)
// - Sentinel-terminated snake (while A[x] === B[y])
// - Branchless bit mask shift (bit <<= 1) and goal check lifted out of loop
function myersRowPruned(V, A, B, rA2, rB2, bits, lo, hi, offset, N, M, limA, limB, wordIdx) {
  let nextLo = 1073741823;
  let nextHi = -1073741823;
  let word = 0;
  let bit = 1;
  let vr = V[offset + lo - 1];

  for (let k = lo; k <= hi; k += 2) {
    const idx = offset + k;
    const va = V[idx + 1];
    const byDel = (vr >>> 0) < N ? vr + 1 : -1;
    const byIns = ((va - k - 1) >>> 0) < M ? va : -1;
    vr = va;

    let outV = DEAD;
    let x;
    if (byDel >= byIns) {
      x = byDel;
      if (x >= 0) {
        word |= bit;
        let y = x - k;
        if (rA2[x] <= limA - k && rB2[y] <= limB + k) {
          while (A[x] === B[y]) {
            x++;
            y++;
          }
          outV = x;
          if (k < nextLo) nextLo = k;
          nextHi = k;
        }
      }
    } else {
      x = byIns;
      let y = x - k;
      if (rA2[x] <= limA - k && rB2[y] <= limB + k) {
        while (A[x] === B[y]) {
          x++;
          y++;
        }
        outV = x;
        if (k < nextLo) nextLo = k;
        nextHi = k;
      }
    }
    V[idx] = outV;
    bit <<= 1;
    if (bit === 0) {
      bits[wordIdx++] = word;
      word = 0;
      bit = 1;
    }
  }

  if (bit !== 1) bits[wordIdx++] = word;
  rowNextLo = nextLo;
  rowNextHi = nextHi;
  rowWordEnd = wordIdx;
}

function myersPruned(N, M, U) {
  const A = aBuf;
  const B = bBuf;
  const rA2 = rA2Buf;
  const rB2 = rB2Buf;
  const delta = N - M;

  const offset = U + 2;
  const V = ensureV(2 * U + 5);
  ensureRows(U);
  const rowLo = rowLoBuf;
  const rowWord = rowWordBuf;

  let x0 = 0;
  while (A[x0] === B[x0]) x0++;
  resX0 = x0;
  if (x0 === N && x0 === M) {
    resD = 0;
    return;
  }

  V[offset] = x0;
  let kLo = 0;
  let kHi = 0;
  let wordPos = 0;

  for (let d = 1; d <= U; d++) {
    const remD = U - d;
    let lo = kLo - 1;
    let hi = kHi + 1;
    if (lo < -d) lo = -d;
    if (hi > d) hi = d;
    const dLo = delta - remD;
    const dHi = delta + remD;
    if (dLo > lo) lo = dLo;
    if (dHi < hi) hi = dHi;
    if (((lo ^ d) & 1) !== 0) lo++;
    if (((hi ^ d) & 1) !== 0) hi--;

    V[offset + kLo - 2] = DEAD;
    V[offset + kHi + 2] = DEAD;

    const rowCount = ((hi - lo) >> 1) + 1;
    const needWords = wordPos + ((rowCount + 31) >>> 5);
    if (traceBits.length < needWords) ensureTraceWords(needWords);

    rowLo[d] = lo;
    rowWord[d] = wordPos;

    myersRowPruned(V, A, B, rA2, rB2, traceBits, lo, hi, offset, N, M, remD + delta, remD - delta, wordPos);

    // Goal (N, M) can only occur on diagonal k = delta = N - M.
    if (lo <= delta && delta <= hi && V[offset + delta] === N) {
      const pos = (delta - lo) >> 1;
      resD = d;
      resEndK = delta;
      resLastOp = (traceBits[wordPos + (pos >>> 5)] >>> (pos & 31)) & 1;
      return;
    }

    wordPos = rowWordEnd;
    kLo = rowNextLo;
    kHi = rowNextHi;
  }
}

function myersSmall(N, M) {
  const A = aBuf;
  const B = bBuf;
  const maxEdit = N + M;
  const delta = N - M;
  const offset = maxEdit + 2;
  const V = ensureV(2 * maxEdit + 5);
  ensureRows(maxEdit);
  const rowLo = rowLoBuf;
  const rowWord = rowWordBuf;

  let x0 = 0;
  while (A[x0] === B[x0]) x0++;
  resX0 = x0;
  if (x0 === N && x0 === M) {
    resD = 0;
    return;
  }

  V[offset] = x0;
  let kLo = 0;
  let kHi = 0;
  let wordPos = 0;

  for (let d = 1; d <= maxEdit; d++) {
    let lo = kLo - 1;
    let hi = kHi + 1;
    if (lo < -d) lo = -d;
    if (hi > d) hi = d;
    if (((lo ^ d) & 1) !== 0) lo++;
    if (((hi ^ d) & 1) !== 0) hi--;

    V[offset + kLo - 2] = DEAD;
    V[offset + kHi + 2] = DEAD;

    const rowCount = ((hi - lo) >> 1) + 1;
    const needWords = wordPos + ((rowCount + 31) >>> 5);
    if (traceBits.length < needWords) ensureTraceWords(needWords);
    const bits = traceBits;

    rowLo[d] = lo;
    rowWord[d] = wordPos;

    let nextLo = 1073741823;
    let nextHi = -1073741823;
    let wordIdx = wordPos;
    let word = 0;
    let bit = 1;
    let vr = V[offset + lo - 1];

    for (let k = lo; k <= hi; k += 2) {
      const idx = offset + k;
      const va = V[idx + 1];
      const byDel = (vr >>> 0) < N ? vr + 1 : -1;
      const byIns = ((va - k - 1) >>> 0) < M ? va : -1;
      vr = va;

      let outV = DEAD;
      if ((byDel & byIns) >= 0) {
        let x;
        if (byDel >= byIns) {
          x = byDel;
          word |= bit;
        } else {
          x = byIns;
        }
        let y = x - k;
        while (A[x] === B[y]) {
          x++;
          y++;
        }
        outV = x;
        if (k < nextLo) nextLo = k;
        nextHi = k;
      }
      V[idx] = outV;
      bit <<= 1;
      if (bit === 0) {
        bits[wordIdx++] = word;
        word = 0;
        bit = 1;
      }
    }

    if (bit !== 1) bits[wordIdx++] = word;
    if (lo <= delta && delta <= hi && V[offset + delta] === N) {
      const pos = (delta - lo) >> 1;
      resD = d;
      resEndK = delta;
      resLastOp = (bits[wordPos + (pos >>> 5)] >>> (pos & 31)) & 1;
      return;
    }

    wordPos = wordIdx;
    kLo = nextLo;
    kHi = nextHi;
  }
}

let resChCount = 0;
let resDeleted = 0;
let resInserted = 0;

function backtrackOps() {
  const foundD = resD;
  const ops = opsBuf;
  const bits = traceBits;
  const rowLo = rowLoBuf;
  const rowWord = rowWordBuf;

  ops[foundD - 1] = resLastOp;
  let bk = resLastOp ? resEndK - 1 : resEndK + 1;
  for (let d = foundD - 1; d >= 1; d--) {
    const pos = (bk - rowLo[d]) >> 1;
    const isDel = (bits[rowWord[d] + (pos >>> 5)] >>> (pos & 31)) & 1;
    ops[d - 1] = isDel;
    bk = isDel ? bk - 1 : bk + 1;
  }
}

function replayOps(prefix) {
  const foundD = resD;
  ensureChanges(foundD + 2);
  const ops = opsBuf;
  const A = aBuf;
  const B = bBuf;
  const chO = chOBuf;
  const chP = chPBuf;
  const chD = chDBuf;
  const chI = chIBuf;

  let chCount = 0;
  let deleted = 0;
  let inserted = 0;
  let x = resX0;
  let y = resX0;
  let inChange = false;
  let curO = 0;
  let curP = 0;
  let curD = 0;
  let curI = 0;

  for (let i = 0; i < foundD; i++) {
    if (!inChange) {
      inChange = true;
      curO = prefix + x;
      curP = prefix + y;
      curD = 0;
      curI = 0;
    }
    if (ops[i] === 1) {
      x++;
      curD++;
      deleted++;
    } else {
      y++;
      curI++;
      inserted++;
    }
    const sx = x;
    while (A[x] === B[y]) {
      x++;
      y++;
    }
    if (x > sx || i === foundD - 1) {
      chO[chCount] = curO;
      chP[chCount] = curP;
      chD[chCount] = curD;
      chI[chCount] = curI;
      chCount++;
      inChange = false;
    }
  }

  resChCount = chCount;
  resDeleted = deleted;
  resInserted = inserted;
}

function groupHunks(chCount) {
  const chO = chOBuf;
  const chD = chDBuf;
  const hunkStarts = hunkStartBuf;
  const hunkEnds = hunkEndBuf;

  let numHunks = 0;
  let hStart = 0;
  let prevEnd = chO[0] + chD[0];
  for (let i = 1; i < chCount; i++) {
    const o = chO[i];
    if (o - prevEnd > 2 * CONTEXT) {
      hunkStarts[numHunks] = hStart;
      hunkEnds[numHunks] = i;
      numHunks++;
      hStart = i;
    }
    prevEnd = o + chD[i];
  }
  hunkStarts[numHunks] = hStart;
  hunkEnds[numHunks] = chCount;
  return numHunks + 1;
}

function emitInteriorHunks(out, aStr, bStr, n, count) {
  const chO = chOBuf;
  const chP = chPBuf;
  const chD = chDBuf;
  const chI = chIBuf;
  const hunkStarts = hunkStartBuf;
  const hunkEnds = hunkEndBuf;

  for (let hi = 0; hi < count; hi++) {
    const hs = hunkStarts[hi];
    const he = hunkEnds[hi];
    const lastIdx = he - 1;
    const firstO = chO[hs];
    const firstP = chP[hs];
    const lastOEnd = chO[lastIdx] + chD[lastIdx];
    const lastPEnd = chP[lastIdx] + chI[lastIdx];

    const oldStart = firstO > CONTEXT ? firstO - CONTEXT : 0;
    const newStart = firstP - (firstO - oldStart);
    const remOld = n - lastOEnd;
    const after = remOld < CONTEXT ? remOld : CONTEXT;
    const oldEnd = lastOEnd + after;
    const newEnd = lastPEnd + after;

    out.push(`@ ${oldStart + 1} ${oldEnd - oldStart} ${newStart + 1} ${newEnd - newStart}\n`);
    let at = oldStart;
    for (let ci = hs; ci < he; ci++) {
      const co = chO[ci];
      const cp = chP[ci];
      const cd = chD[ci];
      const cin = chI[ci];
      for (; at < co; at++) out.push('=' + aStr[at] + '\n');
      for (let j = 0; j < cd; j++) out.push('-' + aStr[co + j] + '\n');
      for (let j = 0; j < cin; j++) out.push('+' + bStr[cp + j] + '\n');
      at = co + cd;
    }
    for (; at < oldEnd; at++) out.push('=' + aStr[at] + '\n');
  }
}

function buildPatch(aStr, aBare, bStr, bBare, n, m, chCount, deleted, inserted) {
  if (chCount === 0) {
    return `${FORMAT} old=${n} new=${m} hunks=0 deleted=0 inserted=0\n`;
  }

  const numHunks = groupHunks(chCount);
  const out = [`${FORMAT} old=${n} new=${m} hunks=${numHunks} deleted=${deleted} inserted=${inserted}\n`];

  // Emit all interior hunks without any bare-line checks (zero deopts across cases).
  if (numHunks > 1) emitInteriorHunks(out, aStr, bStr, n, numHunks - 1);

  // Emit the final hunk (the only hunk that can contain line n-1 or m-1).
  const chO = chOBuf;
  const chP = chPBuf;
  const chD = chDBuf;
  const chI = chIBuf;
  const hs = hunkStartBuf[numHunks - 1];
  const he = hunkEndBuf[numHunks - 1];
  const lastIdx = he - 1;
  const firstO = chO[hs];
  const firstP = chP[hs];
  const lastOEnd = chO[lastIdx] + chD[lastIdx];
  const lastPEnd = chP[lastIdx] + chI[lastIdx];

  const oldStart = firstO > CONTEXT ? firstO - CONTEXT : 0;
  const newStart = firstP - (firstO - oldStart);
  const remOld = n - lastOEnd;
  const after = remOld < CONTEXT ? remOld : CONTEXT;
  const oldEnd = lastOEnd + after;
  const newEnd = lastPEnd + after;

  out.push(`@ ${oldStart + 1} ${oldEnd - oldStart} ${newStart + 1} ${newEnd - newStart}\n`);
  let at = oldStart;
  for (let ci = hs; ci < he; ci++) {
    const co = chO[ci];
    const cp = chP[ci];
    const cd = chD[ci];
    const cin = chI[ci];
    for (; at < co; at++) out.push('=' + aStr[at] + '\n');
    for (let j = 0; j < cd; j++) out.push('-' + aStr[co + j] + '\n');
    if (aBare && cd > 0 && co + cd === n) out.push('%\n');
    for (let j = 0; j < cin; j++) out.push('+' + bStr[cp + j] + '\n');
    if (bBare && cin > 0 && cp + cin === m) out.push('%\n');
    at = co + cd;
  }
  for (; at < oldEnd; at++) out.push('=' + aStr[at] + '\n');
  if (aBare && oldEnd > lastOEnd && oldEnd === n) out.push('%\n');

  return out.join('');
}

export function run(input) {
  if (input === null || typeof input !== 'object' || typeof input.old !== 'string' || typeof input.new !== 'string') {
    throw new TypeError('makefun-diff: the input is { old, new }, two strings');
  }
  const oldText = input.old;
  const newText = input.new;

  if (oldText === newText) {
    if (oldText.length === 0) return `${FORMAT} old=0 new=0 hunks=0 deleted=0 inserted=0\n`;
    let count = 0;
    let pos = -1;
    while ((pos = oldText.indexOf('\n', pos + 1)) !== -1) count++;
    if (oldText.charCodeAt(oldText.length - 1) !== 10) count++;
    return `${FORMAT} old=${count} new=${count} hunks=0 deleted=0 inserted=0\n`;
  }

  let aStr, aBare;
  if (oldText.length === 0) {
    aStr = [];
    aBare = false;
  } else {
    aStr = oldText.split('\n');
    if (aStr[aStr.length - 1] === '') {
      aStr.pop();
      aBare = false;
    } else {
      aBare = true;
    }
  }

  let bStr, bBare;
  if (newText.length === 0) {
    bStr = [];
    bBare = false;
  } else {
    bStr = newText.split('\n');
    if (bStr[bStr.length - 1] === '') {
      bStr.pop();
      bBare = false;
    } else {
      bBare = true;
    }
  }

  const n = aStr.length;
  const m = bStr.length;
  const aLastIdx = aBare ? n - 1 : -1;
  const bLastIdx = bBare ? m - 1 : -1;
  const minLen = n < m ? n : m;

  let prefix = 0;
  while (
    prefix < minLen &&
    aStr[prefix] === bStr[prefix] &&
    (prefix === aLastIdx) === (prefix === bLastIdx)
  ) {
    prefix++;
  }
  let suffix = 0;
  const maxSuf = minLen - prefix;
  while (
    suffix < maxSuf &&
    aStr[n - 1 - suffix] === bStr[m - 1 - suffix] &&
    (n - 1 - suffix === aLastIdx) === (m - 1 - suffix === bLastIdx)
  ) {
    suffix++;
  }

  const N = n - prefix - suffix;
  const M = m - prefix - suffix;

  if (N === 0 && M === 0) {
    return `${FORMAT} old=${n} new=${m} hunks=0 deleted=0 inserted=0\n`;
  }
  if (N === 0) {
    chOBuf[0] = prefix;
    chPBuf[0] = prefix;
    chDBuf[0] = 0;
    chIBuf[0] = M;
    return buildPatch(aStr, aBare, bStr, bBare, n, m, 1, 0, M);
  }
  if (M === 0) {
    chOBuf[0] = prefix;
    chPBuf[0] = prefix;
    chDBuf[0] = N;
    chIBuf[0] = 0;
    return buildPatch(aStr, aBare, bStr, bBare, n, m, 1, N, 0);
  }

  const aMidBare = aBare && suffix === 0;
  const bMidBare = bBare && suffix === 0;
  const nextId = internMiddle(aStr, bStr, prefix, N, M, aMidBare, bMidBare, n, m);

  if (N + M >= 64) {
    const U = computeBounds(N, M, nextId);
    myersPruned(N, M, U);
  } else {
    myersSmall(N, M);
  }

  backtrackOps();
  replayOps(prefix);
  return buildPatch(aStr, aBare, bStr, bBare, n, m, resChCount, resDeleted, resInserted);
}
