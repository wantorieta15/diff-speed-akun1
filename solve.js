// Certified-anchor split Myers — drop-in cepat untuk makefun-diff 1.0.0.
//
// Pendekatan (Akun 1):
//  1. Tokenize ringan: split('\n') saja (tanpa concat per baris); interning
//     per case dari parts (Map<string,int> dibangun ulang tiap case, TANPA
//     cache antar-case). Baris akhir tanpa '\n' ditangani via bare-map supaya
//     tidak pernah bertabrakan id-nya dengan baris ber-'\n' yang sama isinya.
//  2. Trim common prefix/suffix di level ID.
//  3. Anchor = garis count==1 di A DAN di B. Diambil earliest-A LIS atas
//     posisi B (lexicographically paling awal di A) — tie-break ini yang cocok
//     dengan tie-break deletion referensi; patience LIS biasa terbukti salah
//     di swap garis unik.
//  4. Myers exact (tie-break deletion, tanpa edge-pruning, snake penuh — sama
//     persis dengan referensi, di atas ID integer + Int32Array) per segmen
//     antar anchor. Segmen yang equal dilewati tanpa Myers sama sekali;
//     jarak segmen dihitung forward-only tanpa trace (scratch buffer).
//  5. Sertifikasi lokal (WAJIB): tiap anchor yang berbatasan dengan segmen
//     berubah diuji "forced" — Myers exact atas rect gabungan [anchor_prev,
//     anchor_next] harus tetap me-keep anchor itu (dicek langsung saat
//     backtrack, tanpa membangun runs). Anchor yang gagal DIBUANG, segmen
//     digabung dan diuji ulang, sampai fixpoint. Bila tidak konvergen,
//     fallback ke Myers penuh atas seluruh wilayah tengah (exact by
//     construction).
//  6. Emit patch persis aturan referensi (header, hunk, konteks 3, gabung run
//     <=6, `%`, deletions sebelum insertions). Array out berisi potongan
//     string terpisah (op, isi baris, '\n') supaya tidak ada string
//     intermediate op+baris; join sekali di akhir.
//
// Yang SENGAJA tidak dilakukan: sertifikasi-d global via forward-only Myers
// atas teks penuh — terukur ~554 ms/case di VM ini DAN terbukti tidak cukup:
// patience-LIS lolos Sigma(d_seg)==d di 4/4 practice tapi patch-nya tetap
// salah 4/4 (script terpendek lain, bukan script referensi). Local-check
// di atas yang menangkap perbedaan itu.
// Single-thread murni: tanpa setTimeout/sleep/worker.

/** @param {unknown} input */
export function run(input) {
  if (input === null || typeof input !== 'object' || typeof input.old !== 'string' || typeof input.new !== 'string') {
    throw new TypeError('makefun-diff: the input is { old, new }, two strings');
  }
  const partsA = input.old.split('\n');
  const partsB = input.new.split('\n');
  const lastA = partsA[partsA.length - 1];
  const lastB = partsB[partsB.length - 1];
  const n = lastA === '' ? partsA.length - 1 : partsA.length;
  const m = lastB === '' ? partsB.length - 1 : partsB.length;
  const bareA = lastA !== '';
  const bareB = lastB !== '';

  // --- Interning per case (rebuild tiap case) ---
  // Baris akhir tanpa '\n' (bare) TIDAK PERNAH berbagi id dengan baris
  // ber-'\n' yang sama isinya: keduanya baris yang berbeda menurut referensi.
  // Karena itu bare-last selalu lewat bare-map terpisah (dipakai bersama A+B),
  // bukan map utama — tabrakan bisa lintas-teks, jadi cek count satu teks
  // saja tidak cukup.
  const map = new Map();
  const bare = new Map();
  const A = new Int32Array(n);
  const B = new Int32Array(m);
  const cntA = new Int32Array(n + m + 2);
  const cntB = new Int32Array(n + m + 2);
  let nextId = 0;
  for (let i = 0; i < n; i++) {
    const s = partsA[i];
    let id;
    if (bareA && i === n - 1) {
      id = bare.get(s);
      if (id === undefined) { id = nextId++; bare.set(s, id); }
    } else {
      id = map.get(s);
      if (id === undefined) { id = nextId++; map.set(s, id); }
    }
    A[i] = id;
    cntA[id]++;
  }
  for (let j = 0; j < m; j++) {
    const s = partsB[j];
    let id;
    if (bareB && j === m - 1) {
      id = bare.get(s);
      if (id === undefined) { id = nextId++; bare.set(s, id); }
    } else {
      id = map.get(s);
      if (id === undefined) { id = nextId++; map.set(s, id); }
    }
    B[j] = id;
    cntB[id]++;
  }

  // --- Common prefix / suffix di level ID ---
  let prefix = 0;
  while (prefix < n && prefix < m && A[prefix] === B[prefix]) prefix++;
  let suffix = 0;
  while (suffix < n - prefix && suffix < m - prefix && A[n - 1 - suffix] === B[m - 1 - suffix]) suffix++;
  const aEnd = n - suffix;
  const bEnd = m - suffix;

  // --- Anchor: ID unik di kedua teks (dua Int32Array paralel, tanpa
  // alokasi array [a,b] per anchor) ---
  const posB = new Int32Array(nextId + 2).fill(-1);
  for (let j = prefix; j < bEnd; j++) if (cntB[B[j]] === 1) posB[B[j]] = j;
  const anchA = [];
  const anchB = [];
  for (let i = prefix; i < aEnd; i++) {
    const id = A[i];
    if (cntA[id] === 1 && cntB[id] === 1) {
      const j = posB[id];
      if (j >= prefix && j < bEnd) { anchA.push(i); anchB.push(j); }
    }
  }

  let chosen = earliestLis(anchB, m); // indeks ke anchA/anchB
  let segD = computeSegD(A, B, anchA, anchB, chosen, prefix, aEnd, bEnd);
  let converged = false;
  let recheck = null; // null = cek semua; Set = hanya anchor-index ini
  for (let pass = 0; pass < 8; pass++) {
    const fails = localCheckFails(A, B, anchA, anchB, chosen, segD, prefix, aEnd, bEnd, recheck);
    if (fails.length === 0) { converged = true; break; }
    // Tetangga anchor yang dibuang harus dicek ulang (rect gabungannya berubah).
    const drop = new Set(fails);
    const nextRecheck = new Set();
    for (const p of fails) {
      if (p > 0 && !drop.has(p - 1)) nextRecheck.add(chosen[p - 1]);
      if (p + 1 < chosen.length && !drop.has(p + 1)) nextRecheck.add(chosen[p + 1]);
    }
    chosen = chosen.filter((_, idx) => !drop.has(idx));
    recheck = nextRecheck;
    segD = computeSegD(A, B, anchA, anchB, chosen, prefix, aEnd, bEnd);
  }

  runsLen = 0; // runsBuf dipakai ulang antar case (isinya tidak memengaruhi jawaban)
  if (prefix > 0) pushRunFlat(0, prefix);
  if (converged) {
    let pa = prefix;
    let pb = prefix;
    for (let s = 0; s <= chosen.length; s++) {
      const ai = s < chosen.length ? anchA[chosen[s]] : aEnd;
      const bj = s < chosen.length ? anchB[chosen[s]] : bEnd;
      if (segD[s] === 0) pushRunFlat(0, ai - pa);
      else appendSegmentRuns(A, B, pa, ai, pb, bj, segD[s]);
      if (ai < aEnd) {
        pushRunFlat(0, 1);
        pa = ai + 1;
        pb = bj + 1;
      }
    }
  } else {
    // Fallback: Myers penuh atas wilayah tengah (exact by construction).
    appendSegmentRuns(A, B, prefix, aEnd, prefix, bEnd, -1);
  }
  if (suffix > 0) pushRunFlat(0, suffix);
  return emitPatch(partsA, partsB, n, m);
}

// ---------------------------------------------------------------- LIS

// LIS atas posisi B yang lexicographically paling awal di A (earliest-A LIS).
// bVals: posisi B anchor-nya (urut A). Mengembalikan indeks anchor yang dipilih.
// L[i] = panjang LIS yang dimulai di anchor i, dihitung kanan-ke-kiri dengan
// Fenwick suffix-max atas koordinat B (tanpa kompresi: B dalam [0, m)).
// Lalu greedy: ambil anchor paling awal yang bisa melanjutkan LIS maksimum.
function earliestLis(bVals, m) {
  const cnt = bVals.length;
  if (cnt === 0) return [];
  const size = m + 2;
  const bit = new Int32Array(size + 2);
  const L = new Int32Array(cnt);
  let lmax = 0;
  for (let i = cnt - 1; i >= 0; i--) {
    const b = bVals[i];
    // query suffix-max B > b: indeks BIT rev(b)-1 ke bawah (rev(b) = m-b+1)
    let s = 0;
    let idx = m - b;
    while (idx > 0) { const v = bit[idx]; if (v > s) s = v; idx -= idx & -idx; }
    const lv = s + 1;
    L[i] = lv;
    if (lv > lmax) lmax = lv;
    idx = m - b + 1;
    while (idx <= size) { if (lv > bit[idx]) bit[idx] = lv; idx += idx & -idx; }
  }
  const chosen = [];
  let curB = -1;
  let need = lmax;
  for (let i = 0; i < cnt && need > 0; i++) {
    if (bVals[i] > curB && L[i] === need) {
      chosen.push(i);
      curB = bVals[i];
      need--;
    }
  }
  return chosen;
}

// ---------------------------------------------------------------- Myers exact

// Scratch buffer yang dipakai ulang antar panggilan Myers (single-thread).
let traceBuf = new Int32Array(0);
let distV0 = new Int32Array(0);
let distV1 = new Int32Array(0);
let opsBuf = new Int32Array(0);

function ensureTrace(cap) {
  if (traceBuf.length < cap) {
    // Tumbuh ganda (bukan persis cap) supaya copy total tetap O(cap).
    let nc = traceBuf.length > 0 ? traceBuf.length * 2 : 1024;
    while (nc < cap) nc *= 2;
    const nb = new Int32Array(nc);
    nb.set(traceBuf.subarray(0, traceBuf.length));
    traceBuf = nb;
  }
}
function ensureOps(cap) {
  if (opsBuf.length < cap) opsBuf = new Int32Array(cap);
}
function ensureDist(cap) {
  if (distV0.length < cap) { distV0 = new Int32Array(cap); distV1 = new Int32Array(cap); }
}

// Forward Myers dengan trace rows di flat buffer: baris d di offset d*d,
// panjang 2d+1 (total (D+1)^2 int). Mengembalikan { d, k } titik akhir.
// Tie-break persis referensi: deletion menang seri; tanpa edge-pruning.
function myersTrace(A, B, a0, a1, b0, b1) {
  const n = a1 - a0;
  const m = b1 - b0;
  if (n === 0 || m === 0) return { d: n + m, k: n - m, empty: true };
  let x = 0;
  let y = 0;
  while (x < n && y < m && A[a0 + x] === B[b0 + y]) { x++; y++; }
  ensureTrace(1);
  traceBuf[0] = x;
  if (x >= n && y >= m) return { d: 0, k: 0, empty: false };
  const maxD = n + m;
  for (let d = 1; d <= maxD; d++) {
    ensureTrace((d + 1) * (d + 1));
    const rowOff = d * d;
    const prevOff = (d - 1) * (d - 1);
    for (let k = -d; k <= d; k += 2) {
      let xd = -1;
      let xi = -1;
      if (k > -d) {
        const pv = traceBuf[prevOff + (k - 1) + (d - 1)];
        if (pv >= 0 && pv < n) xd = pv + 1;
      }
      if (k < d) {
        const pv = traceBuf[prevOff + (k + 1) + (d - 1)];
        if (pv >= 0) {
          const yPrev = pv - (k + 1);
          if (yPrev < m) xi = pv;
        }
      }
      if (xd < 0 && xi < 0) { traceBuf[rowOff + k + d] = -1; continue; }
      const xc = (xd >= 0 && (xi < 0 || xd >= xi)) ? xd : xi;
      let xx = xc;
      let yy = xc - k;
      while (xx < n && yy < m && A[a0 + xx] === B[b0 + yy]) { xx++; yy++; }
      traceBuf[rowOff + k + d] = xx;
      if (xx >= n && yy >= m) return { d, k, empty: false };
    }
  }
  throw new Error('makefun-diff: the search ended without reaching both ends');
}

// Backtrack dari trace: kumpulkan ops (0 keep, 1 del, 2 ins) ke opsBuf,
// kembalikan panjangnya. Ops dalam urutan maju setelah dibalik di tempat.
function traceOps(A, B, a0, a1, b0, b1, tr) {
  const n = a1 - a0;
  const m = b1 - b0;
  if (tr.empty) {
    // Salah satu sisi kosong: semua del/ins, tanpa keep.
    ensureOps(n + m);
    let w = 0;
    if (n > 0) for (let i = 0; i < n; i++) opsBuf[w++] = 1;
    else for (let j = 0; j < m; j++) opsBuf[w++] = 2;
    return w;
  }
  ensureOps(n + m + 2);
  let w = 0;
  let d = tr.d;
  let k = tr.k;
  let cx = n;
  let cy = m;
  while (d > 0) {
    const prevOff = (d - 1) * (d - 1);
    let xd = -1;
    let xi = -1;
    if (k > -d) {
      const pv = traceBuf[prevOff + (k - 1) + (d - 1)];
      if (pv >= 0 && pv < n) xd = pv + 1;
    }
    if (k < d) {
      const pv = traceBuf[prevOff + (k + 1) + (d - 1)];
      if (pv >= 0) {
        const yPrev = pv - (k + 1);
        if (yPrev < m) xi = pv;
      }
    }
    let xc;
    let del;
    if (xd >= 0 && (xi < 0 || xd >= xi)) { xc = xd; del = true; } else { xc = xi; del = false; }
    const yPre = xc - k;
    const snake = cx - xc;
    for (let t = 0; t < snake; t++) opsBuf[w++] = 0;
    opsBuf[w++] = del ? 1 : 2;
    cx = del ? xc - 1 : xc;
    cy = del ? yPre : yPre - 1;
    k = del ? k - 1 : k + 1;
    d--;
  }
  for (let t = 0; t < cx; t++) opsBuf[w++] = 0;
  // Balik di tempat: ops saat ini terbalik.
  for (let i = 0, j = w - 1; i < j; i++, j--) {
    const tmp = opsBuf[i];
    opsBuf[i] = opsBuf[j];
    opsBuf[j] = tmp;
  }
  return w;
}

// Apakah jalur Myers exact atas rect me-keep titik (tx, ty) relatif?
// Dicek selama backtrack, tanpa membangun runs.
function traceKeeps(A, B, a0, a1, b0, b1, tx, ty) {
  const n = a1 - a0;
  const m = b1 - b0;
  const tr = myersTrace(A, B, a0, a1, b0, b1);
  if (tr.empty) return false;
  let d = tr.d;
  let k = tr.k;
  let cx = n;
  let cy = m;
  while (d > 0) {
    if (cx < tx || cy < ty) return false;
    const prevOff = (d - 1) * (d - 1);
    let xd = -1;
    let xi = -1;
    if (k > -d) {
      const pv = traceBuf[prevOff + (k - 1) + (d - 1)];
      if (pv >= 0 && pv < n) xd = pv + 1;
    }
    if (k < d) {
      const pv = traceBuf[prevOff + (k + 1) + (d - 1)];
      if (pv >= 0) {
        const yPrev = pv - (k + 1);
        if (yPrev < m) xi = pv;
      }
    }
    let xc;
    let del;
    if (xd >= 0 && (xi < 0 || xd >= xi)) { xc = xd; del = true; } else { xc = xi; del = false; }
    const yPre = xc - k;
    // Snake dari (xc, yPre) ke (cx, cy): anchor kept bila (tx,ty) di atasnya.
    if (xc <= tx && tx <= cx && tx - xc === ty - yPre) return true;
    cx = del ? xc - 1 : xc;
    cy = del ? yPre : yPre - 1;
    k = del ? k - 1 : k + 1;
    d--;
  }
  // Snake awal d=0: dari (0,0) ke (cx, cy).
  if (tx <= cx && tx - 0 === ty - 0) return true;
  return false;
}

// Forward-only Myers (tanpa trace): jarak edit saja. Scratch V ganda.
function myersDist(A, B, a0, a1, b0, b1) {
  const n = a1 - a0;
  const m = b1 - b0;
  if (n === 0) return m;
  if (m === 0) return n;
  const maxD = n + m;
  ensureDist(2 * maxD + 3);
  const off = maxD + 1;
  let x = 0;
  let y = 0;
  while (x < n && y < m && A[a0 + x] === B[b0 + y]) { x++; y++; }
  distV0[off] = x;
  if (x >= n && y >= m) return 0;
  let Vp = distV0;
  let Vn = distV1;
  for (let d = 1; d <= maxD; d++) {
    for (let k = -d; k <= d; k += 2) {
      let xd = -1;
      let xi = -1;
      if (k > -d) {
        const pv = Vp[off + (k - 1)];
        if (pv >= 0 && pv < n) xd = pv + 1;
      }
      if (k < d) {
        const pv = Vp[off + (k + 1)];
        if (pv >= 0) {
          const yPrev = pv - (k + 1);
          if (yPrev < m) xi = pv;
        }
      }
      if (xd < 0 && xi < 0) { Vn[off + k] = -1; continue; }
      const xc = (xd >= 0 && (xi < 0 || xd >= xi)) ? xd : xi;
      let xx = xc;
      let yy = xc - k;
      while (xx < n && yy < m && A[a0 + xx] === B[b0 + yy]) { xx++; yy++; }
      Vn[off + k] = xx;
      if (xx >= n && yy >= m) return d;
    }
    const tmp = Vp;
    Vp = Vn;
    Vn = tmp;
  }
  throw new Error('makefun-diff: the search ended without reaching both ends');
}

// Runs penuh sebagai flat Int32Array scratch (pasangan kind,count) —
// menggantikan array-of-array (~18 ribu alokasi kecil/case).
let runsBuf = new Int32Array(0);
let runsLen = 0;
let changesBuf = new Int32Array(0);

function ensureRuns(cap) {
  if (runsBuf.length < cap) {
    let nc = runsBuf.length > 0 ? runsBuf.length * 2 : 1024;
    while (nc < cap) nc *= 2;
    const nb = new Int32Array(nc);
    nb.set(runsBuf.subarray(0, runsLen));
    runsBuf = nb;
  }
}
function ensureChanges(cap) {
  if (changesBuf.length < cap) {
    let nc = changesBuf.length > 0 ? changesBuf.length * 2 : 1024;
    while (nc < cap) nc *= 2;
    const nb = new Int32Array(nc);
    nb.set(changesBuf.subarray(0, changesBuf.length));
    changesBuf = nb;
  }
}

function pushRunFlat(kind, count) {
  if (count <= 0) return;
  if (runsLen >= 2 && runsBuf[runsLen - 2] === kind) { runsBuf[runsLen - 1] += count; return; }
  ensureRuns(runsLen + 2);
  runsBuf[runsLen++] = kind;
  runsBuf[runsLen++] = count;
}

// Apakah irisan A[pa,ai) dan B[pb,bj) identik (panjang sama + isi sama)?
function slicesEqual(A, B, pa, ai, pb, bj) {
  if (ai - pa !== bj - pb) return false;
  for (let i = 0; i < ai - pa; i++) if (A[pa + i] !== B[pb + i]) return false;
  return true;
}

// Jarak edit tiap segmen antar anchor (termasuk kepala/ekor).
function computeSegD(A, B, anchA, anchB, chosen, prefix, aEnd, bEnd) {
  const d = new Int32Array(chosen.length + 1);
  let pa = prefix;
  let pb = prefix;
  for (let s = 0; s <= chosen.length; s++) {
    const ai = s < chosen.length ? anchA[chosen[s]] : aEnd;
    const bj = s < chosen.length ? anchB[chosen[s]] : bEnd;
    d[s] = slicesEqual(A, B, pa, ai, pb, bj) ? 0 : myersDist(A, B, pa, ai, pb, bj);
    pa = ai + 1;
    pb = bj + 1;
  }
  return d;
}

// Tambah runs satu segmen ke runsBuf. dSeg>=0 dari computeSegD (dipakai untuk
// melewati segmen equal); dSeg<0 berarti hitung dari trace (jalur fallback).
function appendSegmentRuns(A, B, a0, a1, b0, b1, dSeg) {
  const n = a1 - a0;
  const m = b1 - b0;
  if (n === 0) { pushRunFlat(2, m); return; }
  if (m === 0) { pushRunFlat(1, n); return; }
  if (dSeg === 0) { pushRunFlat(0, n); return; }
  const tr = myersTrace(A, B, a0, a1, b0, b1);
  const w = traceOps(A, B, a0, a1, b0, b1, tr);
  // Gabungkan op berurutan yang sama dulu: satu pushRunFlat per run,
  // bukan satu panggilan per op.
  let i = 0;
  while (i < w) {
    const kind = opsBuf[i];
    let j = i + 1;
    while (j < w && opsBuf[j] === kind) j++;
    pushRunFlat(kind, j - i);
    i = j;
  }
}

// Uji forced per anchor: Myers exact atas rect gabungan [prev, next] harus
// tetap me-keep anchor itu. Anchor diapit dua segmen d==0 dilewati (rect
// seluruhnya equal -> anchor pasti kept). `only`: bila bukan null, hanya
// anchor yang indeks-anchornya ada di Set itu yang dicek (pass berikutnya
// hanya tetangga anchor yang dibuang yang rect-nya berubah).
function localCheckFails(A, B, anchA, anchB, chosen, segD, prefix, aEnd, bEnd, only) {
  const fails = [];
  for (let i = 0; i < chosen.length; i++) {
    if (only !== null && only !== undefined && !only.has(chosen[i])) continue;
    if (segD[i] === 0 && segD[i + 1] === 0) continue;
    // Rect gabungan [sesudah anchor sebelumnya, sebelum anchor berikut]:
    // pa/pb adalah GARIS anchor sebelumnya (rect mulai pa+1). Untuk anchor
    // pertama, "anchor sebelumnya" adalah prefix bersama — garis terakhirnya
    // prefix-1, jadi rect mulai di garis prefix (garis tengah pertama).
    // (BUG 28 Nov: dulu prefix, rect mulai prefix+1 dan MEMBUANG garis
    // tengah pertama dari uji forced — anchor yang tie-break-nya ditentukan
    // garis itu, mis. "\r\n" hasil flip CRLF atau swap garis duplikat,
    // lolos padahal bukan di jalur referensi; small/191 & small/433.)
    const pa = i > 0 ? anchA[chosen[i - 1]] : prefix - 1;
    const pb = i > 0 ? anchB[chosen[i - 1]] : prefix - 1;
    const na = i + 1 < chosen.length ? anchA[chosen[i + 1]] : aEnd;
    const nb = i + 1 < chosen.length ? anchB[chosen[i + 1]] : bEnd;
    const ai = anchA[chosen[i]];
    const bj = anchB[chosen[i]];
    if (!traceKeeps(A, B, pa + 1, na, pb + 1, nb, ai - (pa + 1), bj - (pb + 1))) fails.push(i);
  }
  return fails;
}

// ---------------------------------------------------------------- emit patch

// Emit patch persis aturan referensi dari runsBuf (pasangan kind,count).
// Varian slice-join: tiap run garis yang sama-op digabung lewat slice+join.
// parts: hasil split('\n'); baris idx < parts.length-1 berakhir '\n',
// baris terakhir (bila ada) tanpa '\n' -> ditulis + newline lalu '%'.
// Change runs dikumpulkan ke changesBuf (flat: o,p,dels,ins).
function emitPatch(partsA, partsB, n, m) {
  let nCh = 0;
  let o = 0;
  let p = 0;
  let deleted = 0;
  let inserted = 0;
  for (let ri = 0; ri < runsLen; ri += 2) {
    const kind = runsBuf[ri];
    const count = runsBuf[ri + 1];
    if (kind === 0) { o += count; p += count; continue; }
    if (nCh === 0 || changesBuf[(nCh - 1) * 4] + changesBuf[(nCh - 1) * 4 + 2] !== o ||
        changesBuf[(nCh - 1) * 4 + 1] + changesBuf[(nCh - 1) * 4 + 3] !== p) {
      ensureChanges(nCh * 4 + 4);
      changesBuf[nCh * 4] = o;
      changesBuf[nCh * 4 + 1] = p;
      changesBuf[nCh * 4 + 2] = 0;
      changesBuf[nCh * 4 + 3] = 0;
      nCh++;
    }
    if (kind === 1) { changesBuf[(nCh - 1) * 4 + 2] += count; o += count; deleted += count; }
    else { changesBuf[(nCh - 1) * 4 + 3] += count; p += count; inserted += count; }
  }
  let nHunks = 0;
  for (let ci = 0; ci < nCh; ci++) {
    if (ci === 0) { nHunks = 1; continue; }
    const prevO = changesBuf[(ci - 1) * 4];
    const prevD = changesBuf[(ci - 1) * 4 + 2];
    if (changesBuf[ci * 4] - (prevO + prevD) > 6) nHunks++;
  }
  if (nCh === 0) nHunks = 0;
  const out = [`makefun-diff/1 old=${n} new=${m} hunks=${nHunks} deleted=${deleted} inserted=${inserted}\n`];
  const lastA = partsA.length - 1;
  const lastB = partsB.length - 1;
  const bareA = n > 0 && lastA === n - 1;
  const bareB = m > 0 && lastB === m - 1;
  function pushRunLines(op, parts, sIdx, eIdx, lastIdx, isBare) {
    if (eIdx <= sIdx) return;
    if (isBare && eIdx - 1 >= lastIdx) {
      for (let i = sIdx; i < eIdx; i++) {
        if (i < lastIdx) out.push(op, parts[i], '\n');
        else out.push(op, parts[i], '\n%\n');
      }
      return;
    }
    out.push(op + parts.slice(sIdx, eIdx).join('\n' + op) + '\n');
  }
  let ci = 0;
  while (ci < nCh) {
    const gStart = ci;
    let gEnd = ci;
    while (gEnd + 1 < nCh) {
      const prevO = changesBuf[gEnd * 4];
      const prevD = changesBuf[gEnd * 4 + 2];
      if (changesBuf[(gEnd + 1) * 4] - (prevO + prevD) > 6) break;
      gEnd++;
    }
    const firstO = changesBuf[gStart * 4];
    const firstP = changesBuf[gStart * 4 + 1];
    const lastO = changesBuf[gEnd * 4];
    const lastP = changesBuf[gEnd * 4 + 1];
    const lastD = changesBuf[gEnd * 4 + 2];
    const lastI = changesBuf[gEnd * 4 + 3];
    const oldStart = Math.max(0, firstO - 3);
    const newStart = firstP - (firstO - oldStart);
    const after = Math.min(3, n - (lastO + lastD));
    const oldEnd = lastO + lastD + after;
    const newEnd = lastP + lastI + after;
    out.push(`@ ${oldStart + 1} ${oldEnd - oldStart} ${newStart + 1} ${newEnd - newStart}\n`);
    let at = oldStart;
    for (let k = gStart; k <= gEnd; k++) {
      const co = changesBuf[k * 4];
      const cp = changesBuf[k * 4 + 1];
      const cd = changesBuf[k * 4 + 2];
      const cn = changesBuf[k * 4 + 3];
      pushRunLines('=', partsA, at, co, lastA, bareA);
      pushRunLines('-', partsA, co, co + cd, lastA, bareA);
      pushRunLines('+', partsB, cp, cp + cn, lastB, bareB);
      at = co + cd;
    }
    pushRunLines('=', partsA, at, oldEnd, lastA, bareA);
    ci = gEnd + 1;
  }
  return out.join('');
}
