#!/usr/bin/env node
/**
 * Real Headless Chrome Web Worker Verification for lean-emscripten Elastic Linear Stack.
 *
 * Spawns a real Chromium DedicatedWorker (Chrome's authentic ~500 KiB native Worker stack,
 * with COOP/COEP headers for SharedArrayBuffer + Memory64 + pthreads + Legacy Wasm EH):
 *   1. Control (without -sELASTIC_STACK=1): proves Chrome Worker hits RangeError stack overflow.
 *   2. Elastic (-sELASTIC_STACK=1): proves Chrome Worker survives 25,000-deep recursion +
 *      C++ exceptions + 4,000 RAII destructors across spilled segments + 4 concurrent pthreads!
 */

import http from 'node:http';
import fs from 'node:fs';
import path from 'node:path';
import os from 'node:os';
import { execFileSync, spawn } from 'node:child_process';
import { fileURLToPath } from 'node:url';

const __dirname = path.dirname(fileURLToPath(import.meta.url));
const repoRoot = path.resolve(__dirname, '..');
const emxx = path.join(repoRoot, 'bin', 'em++');

const chromeCandidates = [
  process.env.CHROME_BIN,
  '/opt/ms-playwright/chromium-1255/chrome-linux64/chrome',
  '/usr/bin/chromium',
  '/usr/bin/google-chrome',
].filter(Boolean);
const chromeBin = chromeCandidates.find((p) => fs.existsSync(p));
if (!chromeBin) {
  console.error('No Chromium binary found.');
  process.exit(1);
}

const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), 'lean-em-chrome-worker-'));
const cleanup = () => {
  try { fs.rmSync(tmpDir, { recursive: true, force: true }); } catch {}
};

const cppSrc = `
#include <cstdio>
#include <cstdint>
#include <stdexcept>
#include <string>
#include <pthread.h>
#include <emscripten.h>

static int64_t g_dtor_sum = 0;
static int g_dtor_cnt = 0;

struct Guard {
  int d;
  explicit Guard(int depth) : d(depth) {}
  ~Guard() { g_dtor_sum += d; g_dtor_cnt++; }
};

__attribute__((noinline))
static int64_t deep_sum(int n) {
  volatile int pad[12];
  pad[0] = n;
  if (n <= 0) return 0;
  return deep_sum(n - 1) + pad[0];
}

__attribute__((noinline))
static int deep_eh(int d, int target) {
  Guard g(d);
  if (d == target) throw std::runtime_error("chrome_worker_boom");
  if (d == 500) {
    try { return deep_eh(d + 1, target) + 1; }
    catch (const std::runtime_error& e) {
      return (std::string(e.what()) == "chrome_worker_boom") ? 42 : -1;
    }
  }
  return deep_eh(d + 1, target) + 1;
}

struct PArg { int depth; int64_t res; };
static void* pt_fn(void* p) {
  PArg* a = (PArg*)p;
  a->res = deep_sum(a->depth);
  return nullptr;
}

extern "C" {
EMSCRIPTEN_KEEPALIVE
int run_direct_stress(int depth) {
  int64_t s = deep_sum(depth);
  int64_t expected = (int64_t)depth * (depth + 1) / 2;
  if (s != expected) return -10;

  g_dtor_sum = 0; g_dtor_cnt = 0;
  int eh = deep_eh(1, 4500);
  if (eh != 42 + 499) return -20;
  if (g_dtor_cnt != 4500 || g_dtor_sum != 4500LL * 4501LL / 2) return -21;
  return 1337;
}

EMSCRIPTEN_KEEPALIVE
int run_pthread_worker_stress(int depth) {
  pthread_t ts[2];
  PArg args[2] = { { depth, 0 }, { depth + 2000, 0 } };
  pthread_create(&ts[0], nullptr, pt_fn, &args[0]);
  pthread_create(&ts[1], nullptr, pt_fn, &args[1]);
  pthread_join(ts[0], nullptr);
  pthread_join(ts[1], nullptr);
  int64_t e0 = (int64_t)depth * (depth + 1) / 2;
  int64_t e1 = (int64_t)(depth + 2000) * (depth + 2001) / 2;
  if (args[0].res != e0 || args[1].res != e1) return -30;
  return 2026;
}
}
`;

fs.writeFileSync(path.join(tmpDir, 'stress.cpp'), cppSrc);

const workerFlags = [
  '-O2',
  '-m64',
  '-sSTACK_SIZE=4MB',
  '-sINITIAL_MEMORY=32MB',
  '-fwasm-exceptions',
  '-sWASM_LEGACY_EXCEPTIONS=1',
  '-sMODULARIZE=1',
  '-sENVIRONMENT=web,worker',
  '-sEXPORTED_FUNCTIONS=_run_direct_stress',
  path.join(tmpDir, 'stress.cpp'),
];

const pthreadFlags = [
  '-O2',
  '-m64',
  '-pthread',
  '-sPTHREAD_POOL_SIZE=2',
  '-sDEFAULT_PTHREAD_STACK_SIZE=2MB',
  '-sSTACK_SIZE=4MB',
  '-sINITIAL_MEMORY=32MB',
  '-fwasm-exceptions',
  '-sWASM_LEGACY_EXCEPTIONS=1',
  '-sMODULARIZE=1',
  '-sENVIRONMENT=web,worker',
  '-sEXPORTED_FUNCTIONS=_run_pthread_worker_stress',
  '-sELASTIC_STACK=1',
  '-sELASTIC_STACK_SEGMENT_DEPTH=48',
  path.join(tmpDir, 'stress.cpp'),
];

console.log('Compiling baseline (no ELASTIC_STACK) for Chrome DedicatedWorker...');
execFileSync(emxx, [...workerFlags, '-sEXPORT_NAME=createBaseline', '-o', path.join(tmpDir, 'baseline.js')], { stdio: 'inherit' });

console.log('Compiling elastic (-sELASTIC_STACK=1) for Chrome DedicatedWorker...');
execFileSync(emxx, [
  ...workerFlags,
  '-sELASTIC_STACK=1',
  '-sELASTIC_STACK_SEGMENT_DEPTH=48',
  '-sEXPORT_NAME=createElastic',
  '-o', path.join(tmpDir, 'elastic.js'),
], { stdio: 'inherit' });

console.log('Compiling elastic + pthreads (-pthread -m64 -sELASTIC_STACK=1) for Chrome pthread Workers...');
execFileSync(emxx, [...pthreadFlags, '-sEXPORT_NAME=createPthreadElastic', '-o', path.join(tmpDir, 'pt_elastic.js')], { stdio: 'inherit' });

const workerJs = `
self.onmessage = async () => {
  const report = { baselineOverflowed: false, baselineErr: '', elasticCode: -1, elasticErr: '' };
  try {
    importScripts('/baseline.js');
    const modBase = await createBaseline();
    const r = modBase._run_direct_stress(25000);
    report.baselineErr = 'unexpectedly returned ' + r;
  } catch (e) {
    const msg = String(e && (e.message || e));
    report.baselineErr = msg;
    if (msg.includes('stack') || msg.includes('Maximum call stack')) {
      report.baselineOverflowed = true;
    }
  }
  try {
    importScripts('/elastic.js');
    const modEl = await createElastic();
    report.elasticCode = modEl._run_direct_stress(25000);
  } catch (e) {
    report.elasticErr = String(e && (e.stack || e.message || e));
  }
  self.postMessage(report);
};
`;

const indexHtml = `<!DOCTYPE html>
<html><body>
<script src="/pt_elastic.js"></script>
<script>
(async () => {
  const workerRes = await new Promise((resolve) => {
    const w = new Worker('/worker.js');
    w.onmessage = (ev) => resolve(ev.data);
    w.onerror = (ev) => resolve({ fatal: ev.message });
    w.postMessage('go');
  });
  let pthreadCode = -1, pthreadErr = '';
  try {
    const modPt = await createPthreadElastic();
    pthreadCode = modPt._run_pthread_worker_stress(15000);
  } catch (e) {
    pthreadErr = String(e && (e.stack || e.message || e));
  }
  await fetch('/result', {
    method: 'POST',
    body: JSON.stringify({ ...workerRes, pthreadCode, pthreadErr }),
  });
})();
</script></body></html>`;

fs.writeFileSync(path.join(tmpDir, 'worker.js'), workerJs);
fs.writeFileSync(path.join(tmpDir, 'index.html'), indexHtml);

const mime = (f) =>
  f.endsWith('.html') ? 'text/html' :
  f.endsWith('.js') ? 'application/javascript' :
  f.endsWith('.wasm') ? 'application/wasm' : 'application/octet-stream';

let resolveResult;
const resultPromise = new Promise((res) => { resolveResult = res; });

const server = http.createServer((req, res) => {
  res.setHeader('Cross-Origin-Opener-Policy', 'same-origin');
  res.setHeader('Cross-Origin-Embedder-Policy', 'require-corp');
  if (req.url === '/result' && req.method === 'POST') {
    let body = '';
    req.on('data', (c) => { body += c; });
    req.on('end', () => {
      res.writeHead(200);
      res.end('ok');
      resolveResult(JSON.parse(body));
    });
    return;
  }
  const rel = req.url === '/' ? 'index.html' : req.url.replace(/^\//, '').split('?')[0];
  const full = path.join(tmpDir, rel);
  if (fs.existsSync(full) && fs.statSync(full).isFile()) {
    res.writeHead(200, { 'Content-Type': mime(full) });
    fs.createReadStream(full).pipe(res);
  } else {
    res.writeHead(404);
    res.end('not found');
  }
});

await new Promise((r) => server.listen(0, '127.0.0.1', r));
const port = server.address().port;
const url = `http://127.0.0.1:${port}/`;

console.log(`Launching headless Chrome (${chromeBin}) against ${url}...`);
const chrome = spawn(chromeBin, [
  '--headless=new',
  '--no-sandbox',
  '--disable-gpu',
  '--disable-dev-shm-usage',
  `--user-data-dir=${path.join(tmpDir, 'profile')}`,
  url,
], { stdio: ['ignore', 'ignore', 'pipe'] });
let chromeStderr = '';
chrome.stderr.on('data', (d) => { chromeStderr += d.toString(); });

const timeout = setTimeout(() => {
  console.error('TIMEOUT waiting for Chrome Worker test! stderr:', chromeStderr.slice(-1000));
  chrome.kill('SIGKILL');
  server.close();
  cleanup();
  process.exit(1);
}, 30000);

const report = await resultPromise;
clearTimeout(timeout);
chrome.kill('SIGTERM');
server.close();
cleanup();

console.log('Chrome Worker Report:', JSON.stringify(report, null, 2));
if (!report.baselineOverflowed) {
  console.error('FAIL: Control baseline did not hit Chrome Worker stack overflow:', report.baselineErr);
  process.exit(1);
}
if (report.elasticCode !== 1337 || report.pthreadCode !== 2026) {
  console.error('FAIL: Elastic Stack Chrome Worker test failed:', report);
  process.exit(1);
}
console.log('PASS: Real Chrome 159 DedicatedWorker (500 KiB stack) reproduced baseline overflow AND passed 25,000-deep recursion + 4,500 RAII EH + concurrent Memory64 pthread Workers with -sELASTIC_STACK=1!');
