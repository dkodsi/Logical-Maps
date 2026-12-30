// NODE_PATH=/path/to/node_modules node scripts/check_core_questions_ui.cjs
// The Conjectures tab's Core Questions: the ranked questions that pmap.py marks as core (no
// premise or one; A ∧ B ⊢ ⊥; A ∧ B ⊢ C with C ⊢ A and C ⊢ B established), in their core order with their
// core scores, above the High-Value Questions, with their own settled share. The Interesting Questions
// follow the High-Value ones, in their stored order. The recorded Conjectures come first of all. Every
// question's turnstile opens it in the Theory Explorer.
const fs=require('node:fs'),path=require('node:path'),assert=require('node:assert/strict');
const {JSDOM,VirtualConsole}=require('jsdom');
const root=path.resolve(__dirname,'..');
const template=fs.readFileSync(path.join(root,'viewer/template.html'),'utf8');
const cert={source_id:'paper',lean:'none',produced_by:'Fixture',checked_by:[]};
const principles=['a','b','c','d'].map(id=>({id,name:id.toUpperCase(),statement:'Principle '+id}));
const rule=(id,premises,conclusion)=>({id,premises,conclusion,status:'proved',certificate:cert,sources:['Fixture'],source_names:['Fixture']});
// c ⇒ a and c ⇒ b are proved, so a ∧ b ⊢ c is core; a ∧ d ⊢ c is not.
const row=o=>({kind:'question',...o});
const rows=[
  row({premises:['a','d'],conclusion:'c',yes:9,no:9,score:9,rank:1,auto_rank:1,auto_claim:'entails'}),
  row({premises:['a','b'],conclusion:'c',yes:5,no:5,score:5,rank:2,auto_rank:2,auto_claim:'entails',core_yes:2,core_no:4,core_score:2.7,core_rank:2}),
  row({premises:['d'],conclusion:'a',yes:3,no:3,score:3,rank:3,auto_rank:3,auto_claim:'entails',core_yes:3,core_no:3,core_score:3,core_rank:1}),
  {kind:'check',model:'m',principle:'d',yes:2,no:2,score:2,rank:4,auto_rank:4,auto_claim:'entails'},
  row({premises:['b','d'],conclusion:'false',yes:1,no:1,score:1,rank:5,auto_rank:5,auto_claim:'entails',core_yes:1,core_no:1,core_score:1,core_rank:3})];
// Bits a,b,c,d = 0..3. Group masks: [premises, conclusions, settled, consistency, core conclusions].
const selection={principles:['a','b','c','d'],groups:[
  [[],'0xf','0xf',null,'0xf'],
  [['d'],'0x7','0x4','open','0x7'],[['b','d'],'0x1','0x0','open','0x0'],
  [['a','b'],'0xc','0x8','refuted','0x4'],[['a','d'],'0x4','0x0','refuted','0x0']]};
const progress={background:null,name:null,principles:[],negative:[],premises:2,questions:18,settled:9,open:9,core:{questions:10,settled:4,open:6},selection};
const data={topic:{id:'core',title:'Core fixture',background:[],source_catalog:[{id:'paper',name:'Paper',kind:'published-paper'}]},
  principles,results:[rule('ca',['c'],'a'),rule('cb',['c'],'b')],models:[{id:'m',name:'M',status:'proved',satisfies:['a'],violates:[],certificate:cert,sources:['Fixture'],source_names:['Fixture']}],
  progress:[progress],
  lynchpins:{skipped:null,reports:[{background:null,name:null,principles:[],negative:[],inconsistent_background:false,classes:[['a'],['b'],['c'],['d']],trivial:[],fitting_models:['m'],open:9,progress,rows,auto:rows,recorded:[]}]}};
const errors=[],vc=new VirtualConsole();vc.on('jsdomError',e=>errors.push(e));
const dom=new JSDOM(template.replace('/*__PMAP_DATA__*/null',()=>JSON.stringify(data)),{url:'http://localhost/?assume=',runScripts:'dangerously',pretendToBeVisual:true,virtualConsole:vc});
const w=dom.window,d=w.document;
const open=(id,v=true)=>{const det=d.getElementById(id);det.open=v;det.dispatchEvent(new w.Event('toggle'));return d.getElementById(id);};
const keys=id=>[...d.querySelectorAll(`#${id} table.lynchpin tbody tr`)].map(tr=>tr.dataset.lynchpin);
try{
  d.querySelector('[data-tab="open"]').click();
  const hv=d.getElementById('lynchpins'),core=d.getElementById('open-core');
  assert.equal(hv.querySelector('summary').textContent.trim(),'High-Value Questions','renamed');
  assert.equal(core.querySelector('summary').textContent.trim(),'Core Questions');
  assert.equal(d.querySelector('#open > details').id,'open-recorded','the recorded conjectures come first');
  assert.equal(d.getElementById('open-recorded').nextElementSibling,core,'then the Core Questions');
  assert.equal(core.nextElementSibling,hv,'immediately above the High-Value Questions');
  assert.equal(hv.nextElementSibling,d.getElementById('open-interesting'),'then the Interesting Questions');
  assert.equal(d.getElementById('open-interesting').hidden,true,'hidden on a map without that list');
  assert.match(core.querySelector('.hint').textContent,/^Core Questions correspond to implications of the form \(a\) ⊢ C, with no premises; \(b\) A ⊢ C.*\(c\) A ∧ B ⊢ ⊥.*\(d\) A ∧ B ⊢ C, where C ⊢ A and C ⊢ B are already established\. Open Core Questions are ranked by how many Core Questions both answers would settle, the geometric mean of if yes and if no/);
  assert.equal(core.open,false,'starts collapsed');
  assert.equal(d.getElementById('open-core-progress').textContent,'5 (41.7%) of 12 Core Questions are open.','its own settled share, from the core masks');
  assert.equal(d.getElementById('open-progress').textContent,'7 (46.7%) of 15 questions with up to two premises are open.');
  open('open-core');
  assert.deepEqual(keys('open-core'),['q|d|a','q|a+b|c','q|b+d|false'],'only the core questions, in core order');
  const cells=[...d.querySelectorAll('#open-core tbody tr')].map(tr=>[...tr.querySelectorAll('td.num')].map(td=>td.textContent));
  assert.deepEqual(cells,[['1','3','3'],['2','2','4'],['3','1','1']],'core ranks and core scores, not the high-value ones');
  open('lynchpins');
  assert.deepEqual(keys('lynchpins'),['q|a+d|c','q|a+b|c','q|d|a','check|m|d','q|b+d|false'],'the High-Value Questions are unchanged');
  // Hiding D drops the questions that mention it, and the core share counts the shown principles only.
  w.eval(`state.openExcluded.add("d"); renderLynchpins()`);
  open('open-core');
  assert.deepEqual(keys('open-core'),['q|a+b|c']);
  assert.equal(d.getElementById('open-core-progress').textContent,'1 (20.0%) of 5 Core Questions are open.');
  // The turnstile opens the question in the explorer, in place of what it was assuming.
  w.eval(`state.openExcluded.delete("d"); renderLynchpins(); theory.positive.add("c"); background.add("d"); negativeBackground.add("c")`);
  const theoryIs=()=>JSON.parse(w.eval(`JSON.stringify([[...theory.positive].sort(),[...theory.negative].sort()])`));
  const ask=k=>w.eval(`exploreQuestion(${JSON.stringify(k[0])},${JSON.stringify(k[1])})`);
  ask([['a'],['b']]);assert.deepEqual(theoryIs(),[['a','d'],['b','c']],'with the background the question was asked under');
  w.eval(`background.delete("d"); negativeBackground.delete("c"); showTab("open")`);
  const turnstile=(id,k)=>d.querySelector(`#${id} [data-lynchpin="${k}"] button.turnstile`);
  turnstile('open-core','q|a+b|c').click();
  assert.deepEqual(theoryIs(),[['a','b'],['c']]);assert.equal(w.eval('state.tab'),'models');
  w.eval('showTab("open")');turnstile('open-core','q|b+d|false').click();
  assert.deepEqual(theoryIs(),[['b','d'],[]],'nothing to deny when the question is consistency');
  w.eval('showTab("open")');assert.equal(turnstile('lynchpins','check|m|d'),null,'a model check has no turnstile');
  assert.deepEqual(errors.map(String),[]);
}finally{w.close();}
// The Interesting Questions: the stored order and scores, up to four premises, thirty rows after the
// shown principles filter, and a question put in many ways shown in its shortest form.
{
  const pairs=[['a','c'],['b','c'],['a','d'],['b','d'],['c','d']];
  const interesting=[row({premises:['a','b','c','d'],conclusion:'false',yes:0,no:7,score:5.25,rank:1}),
    row({premises:['a','b'],premise_sets:[['a','b'],...pairs],conclusion:'false',yes:4,no:2,score:2.5,rank:2}),
    row({premises:['a','b'],premise_sets:[['a','b'],['a','d']],conclusion:'c',yes:0,no:0,score:0,rank:3}),
    row({premises:['a','c'],premise_sets:pairs.slice(0,4),conclusion:'false',yes:0,no:0,score:0,rank:4}),
    ...Array.from({length:30},(_,i)=>row({premises:['a'],conclusion:'b',yes:0,no:0,score:0,rank:i+5}))];
  // Groups: [number of premises, the premises, 3 × conclusion + state], ⊥ after the last principle;
  // state 0 settled with Lean-checked work alone, 1 by other work, 2 open. Added to the 15 short questions.
  const share={questions:20,open:9,lean_open:13,short:true,groups:[[3,0,1,3,6,13],[4,0,1,2,3,14],[3,0,2,3,3,14]]};
  const prog3={...progress,selection:{...selection,groups:selection.groups.map(g=>[...g,g[2],g[3]])},lean:{settled:0,core_settled:0},interesting:share};
  const data3={...data,progress:[prog3],lynchpins:{...data.lynchpins,reports:[{...data.lynchpins.reports[0],interesting}]}};
  const errs=[],vc3=new VirtualConsole();vc3.on('jsdomError',e=>errs.push(e));
  const dom3=new JSDOM(template.replace('/*__PMAP_DATA__*/null',()=>JSON.stringify(data3)),{url:'http://localhost/?assume=',runScripts:'dangerously',pretendToBeVisual:true,virtualConsole:vc3});
  try{
    const w3=dom3.window,d3=w3.document,el=()=>d3.getElementById('open-interesting');d3.querySelector('[data-tab="open"]').click();
    assert.equal(el().querySelector('summary').textContent.trim(),'Interesting Questions');
    assert.equal(el().hidden,false);assert.equal(el().open,false,'starts collapsed');
    el().open=true;el().dispatchEvent(new w3.Event('toggle'));
    const trs=()=>[...el().querySelectorAll('tbody tr')];
    assert.equal(trs().length,30);
    assert.deepEqual([...trs()[0].children].map(td=>td.textContent),['1','A ∧ B ∧ C ∧ D ⊢ ⊥','0','7']);
    assert.equal(trs()[1].querySelector('.stmt').textContent,'A ∧ B (or 5 equivalent combinations) ⊢ ⊥','too long even with the common premises taken out');
    assert.equal(trs()[1].querySelector('.turnstile').dataset.exploreAssume,'a b c d','the explorer is given every combination');
    assert.equal(trs()[2].querySelector('.stmt').textContent,'A ∧ (B or D) ⊢ C','common premises are taken out');
    assert.equal(trs()[3].querySelector('.stmt').textContent,'(A or B) ∧ (C or D) ⊢ ⊥');
    const line=()=>d3.getElementById('open-interesting-progress').textContent;
    assert.equal(line(),'9 (45.0%) of 20 Interesting Questions are open. With Lean-checked work only, 10 (50.0%).');
    w3.eval(`state.openExcluded.add("b"); renderLynchpins()`);
    assert.deepEqual(trs().map(tr=>tr.dataset.lynchpin),['q|a+c|false','q|a+d|c','q|a+c|false'],'only questions about the shown principles');
    const short=Number(d3.getElementById('open-progress').textContent.match(/of (\d+)/)[1]),shortOpen=parseInt(d3.getElementById('open-progress').textContent);
    assert.ok(line().startsWith(`${shortOpen+1} (`)&&line().includes(` of ${short+1} Interesting Questions are open.`),'only the group and conclusion without B are added: '+line());
    w3.eval(`state.openExcluded.delete("b"); state.openExcluded.add("a"); renderLynchpins()`);
    assert.ok(line().includes(` of ${d3.getElementById('open-progress').textContent.match(/of (\d+)/)[1]} `),'every longer question mentions A');
    assert.deepEqual(errs.map(String),[]);
  }finally{dom3.window.close();}
}
// With a Lean index each group also carries what the Lean-checked evidence alone settles, and both
// counts add the questions it leaves open.
{
  const lean=[['0x3',null],['0x0','open'],['0x0','open'],['0x8','open'],['0x0','refuted']];
  const sel={...selection,groups:selection.groups.map((g,i)=>[...g,...lean[i]])};
  const prog={...progress,selection:sel,lean:{settled:4,core_settled:3}};
  const data2={...data,progress:[prog],lynchpins:{...data.lynchpins,reports:[{...data.lynchpins.reports[0],progress:prog}]}};
  const errs=[],vc2=new VirtualConsole();vc2.on('jsdomError',e=>errs.push(e));
  const dom2=new JSDOM(template.replace('/*__PMAP_DATA__*/null',()=>JSON.stringify(data2)),{url:'http://localhost/?assume=',runScripts:'dangerously',pretendToBeVisual:true,virtualConsole:vc2});
  try{
    const d2=dom2.window.document;d2.querySelector('[data-tab="open"]').click();
    assert.equal(d2.getElementById('open-progress').textContent,'7 (46.7%) of 15 questions with up to two premises are open. With Lean-checked work only, 11 (73.3%).');
    assert.equal(d2.getElementById('open-core-progress').textContent,'5 (41.7%) of 12 Core Questions are open. With Lean-checked work only, 9 (75.0%).');
    assert.deepEqual(errs.map(String),[]);
  }finally{dom2.window.close();}
}
console.log('PASS: Core Questions sit above the High-Value Questions and the Interesting Questions below them, list only core questions in core order with core scores, and count their open ones over the shown principles, and with a Lean index the ones Lean-checked work alone leaves open.');
