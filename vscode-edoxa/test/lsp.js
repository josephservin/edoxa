#!/usr/bin/env node
// Smoke test for vscode-edoxa/lsp.js (initialize, documentSymbol, hover, definition, completion, diagnostics).
'use strict';

const cp = require('child_process');
const assert = require('assert');
const fs = require('fs');
const path = require('path');
const { pathToFileURL } = require('url');

const lspPath = path.join(__dirname, '..', 'lsp.js');
const sample = path.join(__dirname, '..', '..', 'edoxac', 'examples', 'bdi.edoxa');
const sampleUri = pathToFileURL(sample).href;
const sampleText = fs.readFileSync(sample, 'utf8');

const proc = cp.spawn(process.execPath, [lspPath], { stdio: ['pipe', 'pipe', 'pipe'] });
let buf = Buffer.alloc(0);
let id = 1;
const waiters = [];
const notifs = [];

function frame(obj) {
  const body = Buffer.from(JSON.stringify(obj), 'utf8');
  proc.stdin.write(`Content-Length: ${body.length}\r\n\r\n`);
  proc.stdin.write(body);
}

function request(method, params) {
  const myId = id++;
  frame({ jsonrpc: '2.0', id: myId, method, params });
  return new Promise(resolve => waiters.push({ id: myId, resolve }));
}

function notify(method, params) {
  frame({ jsonrpc: '2.0', method, params });
}

function waitNotif(method, timeoutMs = 15000) {
  const i = notifs.findIndex(n => n.method === method);
  if (i >= 0) return Promise.resolve(notifs.splice(i, 1)[0]);
  return new Promise((resolve, reject) => {
    const t = setTimeout(() => reject(new Error(`timeout waiting for ${method}`)), timeoutMs);
    waiters.push({ method, resolve: n => { clearTimeout(t); resolve(n); } });
  });
}

proc.stdout.on('data', chunk => {
  buf = Buffer.concat([buf, chunk]);
  for (;;) {
    const end = buf.indexOf('\r\n\r\n');
    if (end < 0) return;
    const m = /Content-Length:\s*(\d+)/i.exec(buf.slice(0, end).toString('ascii'));
    const len = parseInt(m[1], 10);
    if (buf.length < end + 4 + len) return;
    const msg = JSON.parse(buf.slice(end + 4, end + 4 + len).toString('utf8'));
    buf = buf.slice(end + 4 + len);
    if (msg.id !== undefined) {
      const i = waiters.findIndex(w => w.id === msg.id);
      if (i >= 0) waiters.splice(i, 1)[0].resolve(msg.result);
    } else if (msg.method) {
      const i = waiters.findIndex(w => w.method === msg.method);
      if (i >= 0) waiters.splice(i, 1)[0].resolve(msg);
      else notifs.push(msg);
    }
  }
});

(async () => {
  try {
    const init = await request('initialize', { rootUri: pathToFileURL(path.resolve(__dirname, '..', '..')).href });
    assert.strictEqual(init.serverInfo.name, 'edoxa-lsp');
    assert.strictEqual(init.capabilities.hoverProvider, true);

    notify('textDocument/didOpen', {
      textDocument: { uri: sampleUri, languageId: 'edoxa', version: 1, text: sampleText },
    });

    const diag = await waitNotif('textDocument/publishDiagnostics');
    assert.strictEqual(diag.params.diagnostics.length, 0, 'bdi.edoxa should have 0 diagnostics');

    const syms = await request('textDocument/documentSymbol', { textDocument: { uri: sampleUri } });
    assert.ok(syms.length > 0, 'expected document symbols');

    const comps = await request('textDocument/completion', {
      textDocument: { uri: sampleUri },
      position: { line: 0, character: 0 },
    });
    assert.ok(comps.some(c => c.label === 'agent'), 'expected agent keyword completion');

    // Find `main` declaration and verify hover returns its signature
    const mainSym = syms.find(s => s.name === 'main');
    if (mainSym) {
      const hov = await request('textDocument/hover', {
        textDocument: { uri: sampleUri },
        position: mainSym.selectionRange.start,
      });
      assert.ok(hov && hov.contents.value.includes('main'), 'expected hover for main');

      const def = await request('textDocument/definition', {
        textDocument: { uri: sampleUri },
        position: mainSym.selectionRange.start,
      });
      assert.ok(def, 'expected definition for main');
    }

    // lists.member: only the names of lists
    const text = 'module q.\naccumulate lists, agents.\nmain :- lists.append([1], [2], L), lists.\n';
    const uri = pathToFileURL(path.join(path.dirname(sample), 'q.edoxa')).href;
    notify('textDocument/didOpen', { textDocument: { uri, languageId: 'edoxa', version: 1, text } });
    const line = text.split('\n')[2];
    const at = character => ({ textDocument: { uri }, position: { line: 2, character } });
    const own = await request('textDocument/completion', at(line.length));
    assert.ok(own.some(c => c.label === 'append') && !own.some(c => c.label === 'agent'), 'expected the names of lists only');
    const defs = [].concat(await request('textDocument/definition', at(line.indexOf('append') + 2)));
    assert.ok(defs.length && defs.every(d => d.uri.endsWith('/lists.edoxa')), 'expected append of lists');

    // private names: known in their file only. near_f accumulates another module for all and one privately
    const dir = path.join(__dirname, '..', '..', 'edoxac', 'tests', 'nearest');
    const names = async (name, t) => {
      const u = pathToFileURL(path.join(dir, name)).href;
      notify('textDocument/didOpen', { textDocument: { uri: u, languageId: 'edoxa', version: 1, text: t } });
      const all = await request('textDocument/completion', { textDocument: { uri: u }, position: { line: 0, character: 0 } });
      return all.map(c => c.label);
    };
    const user = await names('q1.edoxa', 'module q1.\naccumulate schedules.\nprivate type mine int -> o.\n');
    assert.ok(user.includes('mine'), 'expected the private name of the file itself');
    assert.ok(user.includes('choose_teams') && user.includes('append'), 'expected names of modules that schedules accumulates');
    assert.ok(!user.includes('rev_acc') && !user.includes('melt'), 'expected no private names of other modules');
    const hidden = await names('q2.edoxa', 'module q2.\naccumulate near_f.\n');
    assert.ok(hidden.includes('first_two') && !hidden.includes('append'), 'expected no names that another module accumulates privately');
    const inner = await names('q3.edoxa', 'module q3.\nprivate accumulate lists.\n');
    assert.ok(inner.includes('append'), 'expected the names that the file accumulates privately');

    await request('shutdown', null);
    notify('exit', null);
    console.log(`ok    edoxa-lsp smoke test (${syms.length} symbols, 0 diagnostics, hover/def/completion ok)`);
    process.exit(0);
  } catch (err) {
    console.error('FAIL  edoxa-lsp:', err);
    proc.kill();
    process.exit(1);
  }
})();
