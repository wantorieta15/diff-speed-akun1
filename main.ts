// makefun-diff 1.0.0, the house entry, make.fun's own reference program: the harness runs `node /bot/main.ts` (node22). It reads every case from /input/cases.json (a JSON
// array of {id, input}), answers each one alone with run() from solve.js, and writes /output/answers.json: a JSON
// array of the answers, one per case and in the cases' order. An entry keeps this driver and replaces solve.js with a
// faster module whose run(input) returns the same answer for every input. Outside a container MAKEFUN_INPUT_DIR and MAKEFUN_OUTPUT_DIR stand in for /input and /output.

import { closeSync, fchmodSync, openSync, readFileSync, writeSync } from 'node:fs';
import { join } from 'node:path';
import { setFlagsFromString } from 'node:v8';

// V8's incremental marking off, set before solve.js is imported so all of its work runs under it (the rules: the house
// baseline runs with --no-incremental-marking, and an entry may tune V8's flags too).
setFlagsFromString('--no-incremental-marking');

/** solve.js, imported by its URL (a .js module carries no types) and typed by its contract. */
const { run } = (await import(new URL('./solve.js', import.meta.url).href)) as { run: (input: unknown) => unknown };

const INPUT_DIR = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const OUTPUT_DIR = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

interface DiffCase {
  id: string;
  input: unknown;
}

/** Baca semua case dari /input/cases.json (atau MAKEFUN_INPUT_DIR). */
function loadCases(): DiffCase[] {
  return JSON.parse(readFileSync(join(INPUT_DIR, 'cases.json'), 'utf8')) as DiffCase[];
}

/** Jawab tiap case sendiri-sendiri dengan run(), sesuai urutan case. */
function answerAll(cases: DiffCase[]): unknown[] {
  const answers: unknown[] = [];
  for (const c of cases) answers.push(run(c.input));
  return answers;
}

// Tulis /output/answers.json LANGSUNG via open()+write()+chmod 0o644 —
// tanpa file sementara dan tanpa rename (atomic-write dilarang: entry
// harus terbaca grader apa adanya).
function writeAnswers(answers: unknown[]): void {
  const path = join(OUTPUT_DIR, 'answers.json');
  const fd = openSync(path, 'w');
  try {
    writeSync(fd, JSON.stringify(answers));
    fchmodSync(fd, 0o644);
  } finally {
    closeSync(fd);
  }
}

writeAnswers(answerAll(loadCases()));
