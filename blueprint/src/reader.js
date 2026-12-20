'use strict';
const $=selector=>document.querySelector(selector);
const $$=selector=>Array.from(document.querySelectorAll(selector));
const {rows,graphs}=JSON.parse($('#records').textContent);
const byName=new Map(rows.map(r=>[r.name,r]));
const first='universal_regularity';
const main=$('#main');
const PDF=URL.createObjectURL(new Blob([Uint8Array.from(atob($('#pdf-data').textContent),c=>c.charCodeAt(0))],{type:'application/pdf'}));
$('#firstpage').href=$('#download').href=PDF;
const html=text=>text.replaceAll('&','&amp;').replaceAll('<','&lt;').replaceAll('>','&gt;').replaceAll('"','&quot;');
const link=(r,desc=r.short)=>`<button class="userlink" data-name="${r.name}"><b>${r.id}</b> ${html(desc)}</button>`;
const jump=(name,view,scope)=>[view,name,view==='map'?scope:null].filter(Boolean).join('/');
let selected,view,scope,mode='all',query='',onResize;
function go(name,where=view,which=scope) {
  const next=jump(name,where,which);
  document.body.classList.remove('nav');
  if($('#about').open) $('#about').close();
  if(location.hash.slice(1)===next) render();
  else location.hash=next;
}
function index(reveal) {
  const terms=query.trim().toLowerCase().split(/\s+/);
  let section='', count=0, result='';
  for(const r of rows) {
    if(mode!=='all' && !r[mode]) continue;
    const full=[r.id,r.title,r.short,r.tag,r.heading,r.chapter,'SurfaceEnergies.'+r.name,r.search,r.lean].join(' ').toLowerCase();
    if(!terms.every(t=>full.includes(t))) continue;
    if(section!==r.chapter) {
      result+=`<div class="group">${html(r.chapter)}</div>`;
      section=r.chapter;
    }
    count++;
    const tag=r.numbered||r.name==='barrier_not_mem'?`<span class="role">${html(r.tag)}</span>`:'';
    result+=`<button data-name="${r.name}" class="item${selected===r?' current':''}" aria-current="${selected===r?'true':'false'}"><span class="id">${r.id}</span><span>${tag}${html(r.short)}</span></button>`;
  }
  $('#entries').innerHTML=result||'<p class="faded" style="margin:14px">No matching entries. <button class="textbutton" id="clear">Clear filters</button></p>';
  $('#total').textContent=count+' of '+rows.length+' entries';
  $('#filters').querySelectorAll('button').forEach(b=>{
    b.classList.toggle('active',b.dataset.mode===mode);
    b.setAttribute('aria-pressed',b.dataset.mode===mode);
  });
  const item=$('.item.current');
  if(reveal && item) {
    const panel=$('#entries'), p=panel.getBoundingClientRect(), q=item.getBoundingClientRect();
    if(q.top<p.top+10||q.bottom>p.bottom-5) panel.scrollTop+=q.top-p.top-100;
  }
}
function related(r) {
  const needs=r.links.map(edge=>{
    const v=byName.get(edge.to);
    return `<button class="relation" data-name="${v.name}"><span class="ref">${v.id}</span><span><b>${html(v.title)}</b><span class="why">${edge.why}</span></span><span aria-hidden="true">→</span></button>`;
  }).join('');
  return `<div class="walk"><h3>${needs?'Uses '+r.links.length+(r.links.length===1?' entry':' entries'):'Starting point'}</h3>
  <button class="textbutton" data-view="${view==='map'?'read':'map'}">${view==='map'?'Read statement':'See dependencies'} →</button></div>
  ${needs||'<p class="faded" style="margin-top:12px">No earlier blueprint entry is needed here.</p>'}
  ${r.users.length?'<h3>Used by</h3>'+r.users.map(n=>link(byName.get(n))).join(''):''}`;
}
function body(r){
  if(view==='lean') return `<div class="walk"><h3>${r.definition?'Definition and body':'Theorem declaration'}</h3><button id="copy" class="textbutton">Copy Lean text</button></div>
  <pre id="leanText"><code>${html(r.lean)}</code></pre>
  <p class="faded"><code class="filename">${html(r.origin)}</code></p>
  <p class="faded">This declaration uses the imports and notation of its module, in the <code>SurfaceEnergies</code> namespace.</p>
  ${r.proof?`<details class="proof"><summary>Proof module</summary><p class="faded"><code class="filename">${html(r.provider)}</code></p><pre id="proofText"><code>${html(r.proof)}</code></pre></details>`:''}`;
  return `<div class="math statement">${r.statement}</div><div class="planhead">${r.label}</div><div class="math plan">${r.plan}</div>`;
}
function article(r){
  const i=rows.indexOf(r), before=rows[i-1], after=rows[i+1];
  return `<article>
    <div class="topline"><div class="crumb"><b>${html(r.chapter)}</b><span><i>/</i>${html(r.heading)}</span></div>
    <div class="direction"><span class="count">${r.id} / ${rows.length}</span>
      <button aria-label="Previous entry" ${before?'data-name="'+before.name+'"':'disabled'}>←</button>
      <button aria-label="Next entry" ${after?'data-name="'+after.name+'"':'disabled'}>→</button>
    </div></div>
    <div class="kicker">${html(r.tag)}</div><h1>${html(r.title)}</h1>
    <div class="metadata"><button class="leanlink" data-view="lean" title="Read the Lean declaration">SurfaceEnergies.${r.name}</button><a target="_blank" rel="noopener" href="${PDF}#page=${r.page}">PDF p. ${r.page} ↗</a></div>
    ${body(r)}
    ${related(r)}
    <footer>${before?`<button data-name="${before.name}">← ${html(before.short)}</button>`:'<span></span>'}${after?`<button data-name="${after.name}">${html(after.short)} →</button>`:''}</footer>
    </article>`;
}
function diagram(r){
  main.innerHTML=`<div id="maparea">
    <div class="graphbar"><div><div class="kicker">${r.id} &nbsp; ${html(r.tag)}</div><h1>${html(r.short)}</h1></div>
      <div id="graphFilters"><button data-scope="focus" class="${scope==='focus'?'active':''}">Direct links</button>
      <button data-scope="all" class="${scope==='all'?'active':''}">All entries</button></div></div>
    <p class="faded">Arrows point to the entries used. Select a box to follow the argument. Drag the map to move it.</p>
    <div class="frame"><div class="tools">
      <button class="icon" id="minus" aria-label="Zoom out">−</button><button class="icon" id="plus" aria-label="Zoom in">+</button>
      <button class="icon fit" id="fit">Fit</button><button class="icon fit" id="locate">Center</button>
      <div class="legend"><span><i style="background:#ccebe4"></i>Numbered</span><span><i style="background:#f2f6fa"></i>Definition</span><span><i style="background:white"></i>Supporting</span></div></div>
      <div id="viewport"><div id="graph">${graphs[scope==='all'?'all':r.name]}</div></div></div>
    <div class="faded">Mathematical dependencies · ${scope==='all'?rows.length+' entries, '+rows.reduce((n,e)=>n+e.links.length,0)+' links':'Direct links for '+r.short}</div>${related(r)}</div>`;
  const pane=$('#viewport'), graph=$('#graph'), svg=$('#graph svg');
  const {width:w,height:h}=svg.viewBox.baseVal;
  svg.setAttribute('width',w); svg.setAttribute('height',h);
  for(const node of $$('#graph g.node')){
    const record=rows[Number(node.id.slice(1))-1];
    node.classList.toggle('picked',record===r);
    node.setAttribute('role','button');node.setAttribute('tabindex','0');
    node.setAttribute('aria-label',record.title);node.querySelector('title').textContent=record.title;
    node.dataset.name=record.name;
    node.onkeydown=e=>{if(e.key==='Enter'||e.key===' '){e.preventDefault();go(record.name);}};
  }
  for(const edge of $$('#graph g.edge')){
    const [s,t]=edge.id.slice(1).split('-');
    edge.classList.toggle('on',s===r.id||t===r.id);
    const why=rows[Number(s)-1].links.find(e=>e.to===rows[Number(t)-1].name).why;
    const el=document.createElement('span');el.innerHTML=why;el.querySelectorAll('.katex-mathml').forEach(k=>k.remove());
    edge.querySelector('title').textContent=el.textContent;
  }
  let z,x,y,drag,swallow=false;
  function draw(){graph.style.transform=`translate(${x}px,${y}px) scale(${z})`;}
  function fit(){
    z=Math.min(1.75,(pane.clientWidth-22)/w,(pane.clientHeight-22)/h);
    x=(pane.clientWidth-w*z)/2; y=(pane.clientHeight-h*z)/2; draw();
  }
  function center(){
    z=Math.min(1.6,pane.clientWidth/226); x=0; y=0; draw();
    const p=pane.getBoundingClientRect(), n=$('#graph .picked').getBoundingClientRect();
    x=(p.width-n.width)/2+p.left-n.left; y=(p.height-n.height)/2+p.top-n.top;draw();
  }
  function zoom(k,a=pane.clientWidth/2,b=pane.clientHeight/2){
    const next=Math.max(.04,Math.min(5,z*k));x=a+(x-a)*next/z;y=b+(y-b)*next/z;z=next;draw();
  }
  $('#minus').onclick=()=>zoom(.78);$('#plus').onclick=()=>zoom(1.28);
  $('#fit').onclick=fit;$('#locate').onclick=center;
  pane.onwheel=e=>{
    e.preventDefault();const b=pane.getBoundingClientRect();
    zoom(Math.exp(-Math.sign(e.deltaY)*.13),e.clientX-b.left,e.clientY-b.top);
  };
  pane.onpointerdown=e=>{swallow=false;drag={l:e.clientX,t:e.clientY,x,y};};
  pane.onpointermove=e=>{
    if(!drag)return;
    const dx=e.clientX-drag.l,dy=e.clientY-drag.t;
    if(!swallow&&Math.hypot(dx,dy)<4)return;
    swallow=true;pane.setPointerCapture(e.pointerId);pane.style.cursor='grabbing';x=drag.x+dx;y=drag.y+dy;draw();
  };
  pane.onpointerup=pane.onpointercancel=()=>{drag=null;pane.style.cursor='grab';};
  pane.addEventListener('click',e=>{if(swallow){e.stopPropagation();swallow=false;}},true);
  onResize=()=>{fit();if(z<.62)center();};onResize();
}
function render(){
  const [kind,key,density]=location.hash.slice(1).split('/');
  selected=byName.get(key)||byName.get(first);
  view=['lean','map'].includes(kind)?kind:'read';
  scope=density==='all'?'all':'focus';
  document.title=selected.short+' · SurfaceEnergies';
  $('#pdf').href=PDF+'#page='+selected.page;
  $$('#tabs button').forEach(b=>{b.classList.toggle('active',b.dataset.view===view);b.setAttribute('aria-pressed',b.dataset.view===view);});
  index(true);onResize=null;
  if(view==='map')diagram(selected);else main.innerHTML=article(selected);
  main.scrollTop=0;
}
window.addEventListener('resize',()=>{if(onResize)onResize();});
window.addEventListener('hashchange',render);
$('#search').oninput=e=>{query=e.target.value;index(false);$('#entries').scrollTop=0;};
$('#shortcuts').innerHTML=rows.filter(r=>r.numbered).map(r=>link(r,r.tag)).join('');
$('#brand').onclick=()=>go(first,'read');
$('#help').onclick=()=>$('#about').showModal();
$('#menu').onclick=()=>{document.body.classList.add('nav');index(true);$('#search').focus();};
$('#shadow').onclick=$('#closeMenu').onclick=()=>document.body.classList.remove('nav');
document.addEventListener('keydown',e=>{if(e.key==='Escape')document.body.classList.remove('nav');});
document.addEventListener('click',async e=>{
  const b=e.target.closest('button,[data-name]');
  if(!b||b.disabled)return;
  const d=b.dataset;
  if(d.name) {
    if(!e.target.closest('#entries') && !document.querySelector('#entries [data-name="'+d.name+'"]')){
      mode='all';query='';$('#search').value='';
    }
    go(d.name);
  }
  else if(d.view)go(selected.name,d.view);
  else if(d.scope)go(selected.name,'map',d.scope);
  else if(d.mode||b.id==='clear'){
    mode=d.mode||'all';
    if(b.id==='clear'){query='';$('#search').value='';}
    index(false);$('#entries').scrollTop=0;
  } else if(b.id==='copy'){
    try{await navigator.clipboard.writeText(selected.lean);b.textContent='Copied';}
    catch{const range=document.createRange();range.selectNodeContents($('#leanText'));const sel=getSelection();sel.removeAllRanges();sel.addRange(range);b.textContent='Selected for copying';}
  }
});
render();
