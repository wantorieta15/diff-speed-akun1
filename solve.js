// Certified-anchor split Myers — drop-in cepat untuk makefun-diff 1.0.0.
// Tulis ulang besar (reviser): struktur baru, perilaku byte-identik.
//
// Alur per case:
//   1. tokenize  — split('\n') + interning per case; baris akhir tanpa '\n'
//                  (bare) tidak pernah berbagi id dengan baris ber-'\n'
//                  yang sama isinya (bare-map terpisah).
//   2. trimEdges — buang common prefix/suffix di level ID.
//   3. collectAnchors — garis yang count==1 di A DAN di B.
//   4. earliestLIS — LIS atas posisi B yang lexicographically paling awal
//                      di A (tie-break ini yang cocok dengan tie-break
//                      deletion referensi; patience LIS biasa terbukti
//                      salah di swap garis unik).
//   5. certifyAnchors — tiap anchor yang berbatasan dengan segmen berubah
//                        diuji "forced": Myers exact atas rect gabungan
//                        [anchor[i-2], anchor[i+2]] (rect LEBAR ±2 anchor)
//                        harus tetap me-keep anchor itu. Yang gagal dibuang,
//                        segmen digabung, diuji ulang sampai fixpoint (maks
//                        8 pass). Bila tidak konvergen, fallback ke Myers
//                        penuh atas seluruh wilayah tengah (exact by
//                        construction). Wilayah tengah kecil (<=800 baris
//                        A+B) langsung Myers penuh tanpa anchor — exact
//                        dan murah, menutup kelas bug "anchor saling
//                        melindungi" di kasus kecil.
//   6. buildRuns + renderPatch — emit patch persis aturan referensi
//                        (header, hunk, konteks 3, gabung run <=6, `%`,
//                        deletions sebelum insertions).
//
// FIX OFF-BY-ONE (28 Nov, WAJIB dipertahankan): di anchorFailures, rect
// anchor pertama mulai di `prefix - 1`, BUKAN `prefix`. Rect mulai satu
// garis SEBELUM garis tengah pertama, supaya garis itu ikut diuji forced.
// Dulu rect mulai di prefix+1 dan MEMBUANG garis tengah pertama dari uji
// — anchor yang tie-break-nya ditentukan garis itu (mis. "\r\n" hasil
// flip CRLF atau swap garis duplikat) lolos padahal bukan di jalur
// referensi; uji diferensial gagal 2 mismatch (small/191 dan small/433).
//
// Yang SENGAJA tidak dilakukan: sertifikasi global via forward-only Myers
// atas teks penuh — terukur ~554 ms/case DAN terbukti tidak cukup
// (patience-LIS lolos Sigma(d_seg)==d di 4/4 practice tapi patch-nya
// tetap salah 4/4). Local-check di atas yang menangkap perbedaan itu.
// Single-thread murni: tanpa setTimeout/sleep/worker.

/** @param {unknown} input */
export function run(input) {
  const doc = tokenize(input);
  const edges = trimEdges(doc);
  // Wilayah tengah kecil: Myers penuh langsung (exact by construction,
  // murah di sini) — tanpa anchor, tanpa sertifikasi. Ini yang menutup
  // kelas bug "anchor saling melindungi" di kasus kecil: rect sertifikasi
  // [prev,next] bisa lolos berpasangan padahal bukan di jalur referensi
  // (uji diferensial reviser: 9 mismatch di small/*, semuanya hilang
  // lewat jalur ini — total d lebih besar ATAU tie-break berbeda dari
  // referensi, mis. small/74 dan small/179).
  if ((edges.aEnd - edges.prefix) + (edges.bEnd - edges.prefix) <= SMALL_MIDDLE) {
    buildRuns(doc, edges, null, { chosen: [], segD: new Int32Array(1), converged: false });
    return renderPatch(doc);
  }
  const anchors = collectAnchors(doc, edges);
  const certified = certifyAnchors(doc, edges, anchors);
  buildRuns(doc, edges, anchors, certified);
  return renderPatch(doc);
}

// Batas wilayah tengah (jumlah baris A+B) untuk Myers penuh langsung.
// Di bawah ini trace (D+1)^2 tetap kecil (D <= 800 -> <= ~2,6 MB) dan
// waktunya <10 ms; di atas ini anchor-lah yang membuat solver cepat.
const SMALL_MIDDLE = 800;

// ---------------------------------------------------------------- tokenize

// Satu case jadi dokumen ID integer. `ids` = jumlah id berbeda (dipakai
// untuk ukuran posB). Baris akhir tanpa '\n' (bare) di-intern lewat
// bare-map terpisah supaya tidak pernah bertabrakan id-nya dengan baris
// ber-'\n' yang sama isinya — tabrakan bisa lintas-teks, jadi cek count
// satu teks saja tidak cukup.
function tokenize(input) {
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

  const map = new Map();
  const bare = new Map();
  const A = new Int32Array(n);
  const B = new Int32Array(m);
  const cntA = new Int32Array(n + m + 2);
  const cntB = new Int32Array(n + m + 2);
  let nextId = 0;
  const intern = (s, isBareLast) => {
    const table = isBareLast ? bare : map;
    let id = table.get(s);
    if (id === undefined) { id = nextId++; table.set(s, id); }
    return id;
  };
  for (let i = 0; i < n; i++) {
    const id = intern(partsA[i], bareA && i === n - 1);
    A[i] = id;
    cntA[id]++;
  }
  for (let j = 0; j < m; j++) {
    const id = intern(partsB[j], bareB && j === m - 1);
    B[j] = id;
    cntB[id]++;
  }
  return { partsA, partsB, A, B, cntA, cntB, n, m, ids: nextId };
}

// ---------------------------------------------------------------- trim + anchor

// Common prefix/suffix di level ID; wilayah tengah [prefix, aEnd) x [prefix, bEnd).
function trimEdges(doc) {
  const { A, B, n, m } = doc;
  let prefix = 0;
  while (prefix < n && prefix < m && A[prefix] === B[prefix]) prefix++;
  let suffix = 0;
  while (suffix < n - prefix && suffix < m - prefix && A[n - 1 - suffix] === B[m - 1 - suffix]) suffix++;
  return { prefix, suffix, aEnd: n - suffix, bEnd: m - suffix };
}

// Anchor: ID unik di kedua teks. Dua array paralel (tanpa alokasi [a,b]
// per anchor); `a`/`b` urut naik di A.
function collectAnchors(doc, edges) {
  const { A, B, cntA, cntB, ids } = doc;
  const { prefix, aEnd, bEnd } = edges;
  const posB = new Int32Array(ids + 2).fill(-1);
  for (let j = prefix; j < bEnd; j++) if (cntB[B[j]] === 1) posB[B[j]] = j;
  const a = [];
  const b = [];
  for (let i = prefix; i < aEnd; i++) {
    const id = A[i];
    if (cntA[id] === 1 && cntB[id] === 1) {
      const j = posB[id];
      if (j >= prefix && j < bEnd) { a.push(i); b.push(j); }
    }
  }
  return { a, b };
}

// ---------------------------------------------------------------- LIS

// LIS atas posisi B yang lexicographically paling awal di A (earliest-A LIS).
// bVals: posisi B anchor-nya (urut A). Mengembalikan indeks anchor yang dipilih.
// L[i] = panjang LIS yang dimulai di anchor i, dihitung kanan-ke-kiri dengan
// Fenwick suffix-max atas koordinat B (tanpa kompresi: B dalam [0, m)).
// Lalu greedy: ambil anchor paling awal yang bisa melanjutkan LIS maksimum.
function earliestLIS(bVals, m) {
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

// Satu langkah maju Myers pada diagonal k di jarak edit d.
// prevAt(kk) membaca x terjauh baris sebelumnya pada diagonal kk.
// Mengembalikan x terjauh setelah snake, atau -1 bila diagonal tak
// terjangkau. Tie-break persis referensi: deletion menang seri
// (fromDel >= fromIns); tanpa edge-pruning; snake penuh.
function stepForward(prevAt, d, k, n, m, A, B, a0, b0) {
  let fromDel = -1;
  let fromIns = -1;
  if (k > -d) {
    const pv = prevAt(k - 1);
    if (pv >= 0 && pv < n) fromDel = pv + 1;
  }
  if (k < d) {
    const pv = prevAt(k + 1);
    if (pv >= 0 && pv - (k + 1) < m) fromIns = pv;
  }
  if (fromDel < 0 && fromIns < 0) return -1;
  const x0 = (fromDel >= 0 && (fromIns < 0 || fromDel >= fromIns)) ? fromDel : fromIns;
  let x = x0;
  let y = x0 - k;
  while (x < n && y < m && A[a0 + x] === B[b0 + y]) { x++; y++; }
  return x;
}

// Satu langkah mundur dari trace: dari (d, k) ke pendahulunya.
// Mengembalikan { xc, yPre, del }: posisi sebelum snake terakhir + jenis edit.
function backtrackStep(d, k, n, m) {
  const prevOff = (d - 1) * (d - 1);
  let fromDel = -1;
  let fromIns = -1;
  if (k > -d) {
    const pv = traceBuf[prevOff + (k - 1) + (d - 1)];
    if (pv >= 0 && pv < n) fromDel = pv + 1;
  }
  if (k < d) {
    const pv = traceBuf[prevOff + (k + 1) + (d - 1)];
    if (pv >= 0 && pv - (k + 1) < m) fromIns = pv;
  }
  let xc;
  let del;
  if (fromDel >= 0 && (fromIns < 0 || fromDel >= fromIns)) { xc = fromDel; del = true; }
  else { xc = fromIns; del = false; }
  return { xc, yPre: xc - k, del };
}

// Forward Myers dengan trace rows di flat buffer: baris d di offset d*d,
// panjang 2d+1 (total (D+1)^2 int). Mengembalikan { d, k } titik akhir.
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
    const prevAt = (kk) => traceBuf[prevOff + kk + (d - 1)];
    for (let k = -d; k <= d; k += 2) {
      const xx = stepForward(prevAt, d, k, n, m, A, B, a0, b0);
      traceBuf[rowOff + k + d] = xx;
      if (xx >= n && xx - k >= m) return { d, k, empty: false };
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
    const { xc, yPre, del } = backtrackStep(d, k, n, m);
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
    const { xc, yPre, del } = backtrackStep(d, k, n, m);
    // Snake dari (xc, yPre) ke (cx, cy): anchor kept bila (tx,ty) di atasnya.
    if (xc <= tx && tx <= cx && tx - xc === ty - yPre) return true;
    cx = del ? xc - 1 : xc;
    cy = del ? yPre : yPre - 1;
    k = del ? k - 1 : k + 1;
    d--;
  }
  // Snake awal d=0: dari (0,0) ke (cx, cy).
  if (tx <= cx && tx === ty) return true;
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
    const prevAt = (kk) => Vp[off + kk];
    for (let k = -d; k <= d; k += 2) {
      const xx = stepForward(prevAt, d, k, n, m, A, B, a0, b0);
      Vn[off + k] = xx;
      if (xx >= n && xx - k >= m) return d;
    }
    const tmp = Vp;
    Vp = Vn;
    Vn = tmp;
  }
  throw new Error('makefun-diff: the search ended without reaching both ends');
}

// ---------------------------------------------------------------- sertifikasi

// Apakah irisan A[pa,ai) dan B[pb,bj) identik (panjang sama + isi sama)?
function slicesEqual(A, B, pa, ai, pb, bj) {
  if (ai - pa !== bj - pb) return false;
  for (let i = 0; i < ai - pa; i++) if (A[pa + i] !== B[pb + i]) return false;
  return true;
}

// Jarak edit tiap segmen antar anchor (termasuk kepala/ekor).
function segmentDistances(doc, edges, anchors, chosen) {
  const { A, B } = doc;
  const { prefix, aEnd, bEnd } = edges;
  const d = new Int32Array(chosen.length + 1);
  let pa = prefix;
  let pb = prefix;
  for (let s = 0; s <= chosen.length; s++) {
    const ai = s < chosen.length ? anchors.a[chosen[s]] : aEnd;
    const bj = s < chosen.length ? anchors.b[chosen[s]] : bEnd;
    d[s] = slicesEqual(A, B, pa, ai, pb, bj) ? 0 : myersDist(A, B, pa, ai, pb, bj);
    pa = ai + 1;
    pb = bj + 1;
  }
  return d;
}

// Uji forced per anchor: Myers exact atas rect gabungan harus tetap
// me-keep anchor itu. Rect-nya DILEBARKAN ke anchor ±2 (bukan ±1):
// rect [anchor[i-2], anchor[i+2]] — sepasang anchor yang "saling
// melindungi" (masing-masing lolos di rect yang dibatasi pasangannya,
// padahal bukan di jalur referensi) tidak lolos di rect lebar, karena
// rect-nya tidak lagi dibatasi pasangan itu sendiri. Konspirasi butuh
// >=3 anchor berurutan, bukan 2.
// Anchor yang SEMUA segmen di dalam rect lebarnya d==0 dilewati (rect
// seluruhnya equal -> anchor pasti kept). `only`: bila bukan null, hanya
// anchor yang indeks-anchornya ada di Set itu yang dicek (pass berikutnya
// hanya tetangga anchor yang dibuang yang rect-nya berubah).
function anchorFailures(doc, edges, anchors, chosen, segD, only) {
  const { A, B } = doc;
  const { prefix, aEnd, bEnd } = edges;
  const fails = [];
  for (let i = 0; i < chosen.length; i++) {
    if (only !== null && only !== undefined && !only.has(chosen[i])) continue;
    // Segmen di dalam rect lebar: s = i-1..i+2 (dibatasi [0, chosen.length]).
    const lo = Math.max(0, i - 1);
    const hi = Math.min(chosen.length, i + 2);
    let allEqual = true;
    for (let s = lo; s <= hi; s++) if (segD[s] !== 0) { allEqual = false; break; }
    if (allEqual) continue;
    // Rect gabungan [sesudah anchor i-2, sebelum anchor i+2]:
    // pa/pb adalah GARIS anchor i-2 (rect mulai pa+1). Untuk anchor di
    // dekat awal, "anchor sebelumnya" adalah prefix bersama — garis
    // terakhirnya prefix-1, jadi rect mulai di garis prefix (garis tengah
    // pertama).
    // FIX OFF-BY-ONE (28 Nov, JANGAN diubah ke `prefix`): dulu rect mulai
    // prefix+1 dan MEMBUANG garis tengah pertama dari uji forced — anchor
    // yang tie-break-nya ditentukan garis itu, mis. "\r\n" hasil flip CRLF
    // atau swap garis duplikat, lolos padahal bukan di jalur referensi;
    // small/191 & small/433.
    const pa = i - 2 >= 0 ? anchors.a[chosen[i - 2]] : prefix - 1;
    const pb = i - 2 >= 0 ? anchors.b[chosen[i - 2]] : prefix - 1;
    const na = i + 2 < chosen.length ? anchors.a[chosen[i + 2]] : aEnd;
    const nb = i + 2 < chosen.length ? anchors.b[chosen[i + 2]] : bEnd;
    const ai = anchors.a[chosen[i]];
    const bj = anchors.b[chosen[i]];
    if (!traceKeeps(A, B, pa + 1, na, pb + 1, nb, ai - (pa + 1), bj - (pb + 1))) fails.push(i);
  }
  return fails;
}

// Sertifikasi anchor sampai fixpoint (maks 8 pass). Mengembalikan
// { chosen, segD, converged }. Bila tidak konvergen, pemanggil memakai
// fallback Myers penuh (exact by construction).
function certifyAnchors(doc, edges, anchors) {
  let chosen = earliestLIS(anchors.b, doc.m);
  let segD = segmentDistances(doc, edges, anchors, chosen);
  let recheck = null; // null = cek semua; Set = hanya anchor-index ini
  for (let pass = 0; pass < 8; pass++) {
    const fails = anchorFailures(doc, edges, anchors, chosen, segD, recheck);
    if (fails.length === 0) return { chosen, segD, converged: true };
    // Tetangga anchor yang dibuang harus dicek ulang (rect gabungannya berubah):
    // rect lebar mencakup ±2, jadi recheck posisi p-2..p+2.
    const drop = new Set(fails);
    const nextRecheck = new Set();
    for (const p of fails) {
      for (let q = p - 2; q <= p + 2; q++) {
        if (q !== p && q >= 0 && q < chosen.length && !drop.has(q)) nextRecheck.add(chosen[q]);
      }
    }
    chosen = chosen.filter((_, idx) => !drop.has(idx));
    recheck = nextRecheck;
    segD = segmentDistances(doc, edges, anchors, chosen);
  }
  return { chosen, segD, converged: false };
}

// ---------------------------------------------------------------- runs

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

function pushRun(kind, count) {
  if (count <= 0) return;
  if (runsLen >= 2 && runsBuf[runsLen - 2] === kind) { runsBuf[runsLen - 1] += count; return; }
  ensureRuns(runsLen + 2);
  runsBuf[runsLen++] = kind;
  runsBuf[runsLen++] = count;
}

// Tambah runs satu segmen ke runsBuf. dSeg>=0 dari segmentDistances
// (dipakai untuk melewati segmen equal); dSeg<0 berarti hitung dari trace
// (jalur fallback).
function appendSegmentRuns(A, B, a0, a1, b0, b1, dSeg) {
  const n = a1 - a0;
  const m = b1 - b0;
  if (n === 0) { pushRun(2, m); return; }
  if (m === 0) { pushRun(1, n); return; }
  if (dSeg === 0) { pushRun(0, n); return; }
  const tr = myersTrace(A, B, a0, a1, b0, b1);
  const w = traceOps(A, B, a0, a1, b0, b1, tr);
  // Gabungkan op berurutan yang sama dulu: satu pushRun per run,
  // bukan satu panggilan per op.
  let i = 0;
  while (i < w) {
    const kind = opsBuf[i];
    let j = i + 1;
    while (j < w && opsBuf[j] === kind) j++;
    pushRun(kind, j - i);
    i = j;
  }
}

// Susun runsBuf untuk satu case (dipakai ulang antar case; isinya tidak
// memengaruhi jawaban case lain).
function buildRuns(doc, edges, anchors, certified) {
  const { A, B } = doc;
  const { prefix, suffix, aEnd, bEnd } = edges;
  const { chosen, segD, converged } = certified;
  runsLen = 0; // runsBuf dipakai ulang antar case
  if (prefix > 0) pushRun(0, prefix);
  if (converged) {
    let pa = prefix;
    let pb = prefix;
    for (let s = 0; s <= chosen.length; s++) {
      const ai = s < chosen.length ? anchors.a[chosen[s]] : aEnd;
      const bj = s < chosen.length ? anchors.b[chosen[s]] : bEnd;
      if (segD[s] === 0) pushRun(0, ai - pa);
      else appendSegmentRuns(A, B, pa, ai, pb, bj, segD[s]);
      if (ai < aEnd) {
        pushRun(0, 1);
        pa = ai + 1;
        pb = bj + 1;
      }
    }
  } else {
    // Fallback: Myers penuh atas wilayah tengah (exact by construction).
    appendSegmentRuns(A, B, prefix, aEnd, prefix, bEnd, -1);
  }
  if (suffix > 0) pushRun(0, suffix);
}

// ---------------------------------------------------------------- emit patch

// Emit patch persis aturan referensi dari runsBuf (pasangan kind,count).
// Varian slice-join: tiap run garis yang sama-op digabung lewat slice+join.
// parts: hasil split('\n'); baris idx < parts.length-1 berakhir '\n',
// baris terakhir (bila ada) tanpa '\n' -> ditulis + newline lalu '%'.
// Change runs dikumpulkan ke changesBuf (flat: o,p,dels,ins).
function renderPatch(doc) {
  const { partsA, partsB, n, m } = doc;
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
  function emitLines(op, parts, sIdx, eIdx, lastIdx, isBare) {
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
      emitLines('=', partsA, at, co, lastA, bareA);
      emitLines('-', partsA, co, co + cd, lastA, bareA);
      emitLines('+', partsB, cp, cp + cn, lastB, bareB);
      at = co + cd;
    }
    emitLines('=', partsA, at, oldEnd, lastA, bareA);
    ci = gEnd + 1;
  }
  return out.join('');
}
