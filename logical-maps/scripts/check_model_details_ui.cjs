// Exercise the builder's split payload without a network. Deliver its script
// manually to test slow requests, navigation during a load and retries.
const fs = require('node:fs'), path = require('node:path'), assert = require('node:assert/strict');
const {execFileSync} = require('node:child_process');
const {JSDOM, VirtualConsole} = require('jsdom');
const root = path.resolve(__dirname, '..');
const template = fs.readFileSync(path.join(root, 'viewer/template.html'), 'utf8');
const fixture = {
  topic: {id:'split', title:'Split map', background:[], default_tab:'lattice'},
  principles: ['a','b','c'].map(id => ({id, name:id.toUpperCase(), statement:'Principle ' + id})),
  results: [], server_analysis: {conjectures:{}},
  models: ['m','n'].map(id => ({
    id, name:'Model ' + id, satisfies:['a'], violates:['b'], status:'proved',
    certificate:{date:'2026-01-01', produced_by:'Fixture', lean:'none'},
    definition:'The construction for ' + id + '.',
    arguments:[{holds:['a'], by:'Fixture', text:'Shared argument about [[b]]. ' + 'Repeated text. '.repeat(8)},
               {fails:['b'], by:'Fixture', text:'Individual calculation for ' + id + '.'}]
  }))
};
const [data, script] = JSON.parse(execFileSync('python3', ['-c', `
import json, sys, tempfile
from pathlib import Path
from scripts import pmap
data = json.load(sys.stdin)
engine = pmap.Engine([p['id'] for p in data['principles']], data['results'], data['models'])
payload = pmap.share_repeats(pmap.compact_viewer_payload(data), shortest=10)
with tempfile.TemporaryDirectory() as folder:
    page = pmap.write_page_chunks(payload, Path(folder), engine)
    print(json.dumps([page, (Path(folder) / page['chunks']['model-details']).read_text()]))
`], {input:JSON.stringify(fixture), cwd:root, encoding:'utf8'}));
const pages = [], errors = [];
function page(hash = '') {
  const vc = new VirtualConsole();
  vc.on('jsdomError', e => errors.push(String(e)));
  const dom = new JSDOM(template.replace('/*__PMAP_DATA__*/null', () => JSON.stringify(data)),
    {url:'https://maps.example/' + hash, runScripts:'dangerously', pretendToBeVisual:true, virtualConsole:vc});
  pages.push(dom);
  return dom.window;
}
const requests = w => [...w.document.querySelectorAll('script[src^="model-details-"]')];
function deliver(w) { w.eval(script); requests(w).at(-1).onload(); }
try {
  const w = page(), d = w.document;
  assert.equal(requests(w).length, 0);
  assert.deepEqual([...w.referencedBy('b')], ['m','n'], 'Backlinks include unloaded prose');
  assert.equal(w.eval("pairStatus('a','b').status"), 'independent');
  assert.equal(w.eval("pairStatus('a','c').status"), 'open');
  w.openPage({type:'model', id:'m'});
  assert.equal(requests(w).length, 1);
  d.querySelector('#page-back').click();
  deliver(w);
  assert.equal(d.querySelector('#pane-lattice').dataset.active, 'true', 'A late response cannot reopen a record');
  w.openPage({type:'model', id:'n'});
  assert.equal(requests(w).length, 1);
  assert.match(d.querySelector('#page').textContent, /The construction for n/);
  assert.deepEqual(JSON.parse(w.eval('JSON.stringify(MODELS)')), fixture.models);

  const deep = page('#model/m');
  assert.equal(requests(deep).length, 1);
  requests(deep)[0].onerror();
  deep.document.querySelector('#page [data-retry]').click();
  deliver(deep);
  assert.match(deep.document.querySelector('#page').textContent, /The construction for m/);

  const search = page(), doc = search.document;
  doc.querySelector('[data-tab="results"]').click();
  assert.equal(requests(search).length, 0);
  const input = doc.getElementById('search');
  input.value = 'individual calculation for n';
  input.dispatchEvent(new search.Event('input'));
  search.flushChanges();
  assert.equal(requests(search).length, 1);
  deliver(search);
  assert.deepEqual([...doc.querySelectorAll('#results tr')].map(r => r.dataset.id), ['n']);
  assert.deepEqual(errors, []);
  console.log('PASS: split model records, backlinks, verdicts, late navigation, deep links, retry and Changes search.');
} finally { pages.forEach(p => p.window.close()); }
