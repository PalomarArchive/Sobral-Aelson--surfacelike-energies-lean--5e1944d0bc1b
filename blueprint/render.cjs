// Render all mathematics and layouts at build time. The reader makes no network requests.
const fs = require('node:fs'), path = require('node:path');
const katex = require('katex'), viz = require('@viz-js/viz');
const target = process.argv[2];
const versions = require('./package.json').dependencies;
for (const [name, actual] of [['katex', katex.version], ['@viz-js/viz', require(path.resolve(path.dirname(require.resolve('@viz-js/viz')), '../package.json')).version]]) {
  if (versions[name] !== actual) throw Error('Expected '+name+' '+versions[name]+', got '+actual);
}
const read = p => fs.readFileSync(p, 'utf8');
const {rows} = JSON.parse(read(path.join(target, 'entries.json')));
const dist = path.dirname(require.resolve('katex'));
const css = read(path.join(dist,'katex.min.css')).replace(/src:url\(fonts\/([^)]*\.woff2)\)[^;}]*/g,
  (_,file)=>'src:url(data:font/woff2;base64,'+fs.readFileSync(path.join(dist,'fonts',file)).toString('base64')+') format("woff2")');
if (/url\((?!data:)/.test(css)) throw Error('Remote font in reader');
const escape = text => text.replaceAll('&','&amp;').replaceAll('<','&lt;').replaceAll('>','&gt;');
function prose(text) {
  let result = '', at = 0;
  const plain = s => escape(s).replaceAll('\n\n','<span class="break"></span>');
  for (const m of text.matchAll(/\\\[([\s\S]*?)\\\]|\$([^$]+)\$/g)) {
    const literal = text.slice(at, m.index);
    if (/[$\\]/.test(literal)) throw Error(literal);
    result += plain(literal);
    result += katex.renderToString((m[1] ?? m[2]).trim(), {
      displayMode:m[1] !== undefined, output:'htmlAndMathml', strict:'error', throwOnError:true,
      macros:{'\\fint':'\\mathop{\\mathrlap{\\mkern2mu{-}}\\int}\\nolimits'}});
    at = m.index + m[0].length;
    if (m[2] && /^[.,)]/.test(text.slice(at))) result+='\u2060';
  }
  if (/[$\\]/.test(text.slice(at))) throw Error(text.slice(at));
  return result + plain(text.slice(at));
}
const find = name => rows.find(row=>row.name === name);
for (const row of rows) {
  row.search = [row.statement, row.plan].join(' ');
  row.statement = prose(row.statement);
  row.plan = prose(row.plan);
  row.links.forEach(edge=>edge.why=prose(edge.why));
  row.users = rows.filter(r=>r.links.some(e=>e.to===row.name)).map(r=>r.name);
}
// Directed edges lead from the selected claim to a mathematical prerequisite.
function graph(engine, focus) {
  const active = focus && new Set([focus.name, ...focus.users, ...focus.links.map(e=>e.to)]);
  const list = rows.filter(r=>!active || active.has(r.name));
  const dot = ['digraph guide { graph [rankdir=LR, bgcolor="transparent", pad=".08", nodesep=".21", ranksep=".54", outputorder=edgesfirst];',
    'node [fontname="Arial", fontsize=12, shape=box, style="filled,rounded", margin=".16,.12", color="#77929b", fontcolor="#142d40"];',
    'edge [arrowsize=.64, color="#7994a1", penwidth=1.15];'];
  for (const r of list) {
    const color = r.numbered ? '#ccebe4' : r.definition ? '#f2f6fa' : 'white';
    const label = r.id+'   '+r.short;
    dot.push(r.name+' [id="v'+r.id+'", fillcolor="'+color+'", label='+JSON.stringify(label)+'];');
    for (const link of r.links) {
      if (!focus || r===focus || link.to===focus.name) {
        dot.push(r.name+' -> '+link.to+' [id="e'+r.id+'-'+find(link.to).id+'"];');
      }
    }
  }
  dot.push('}');
  const svg = engine.renderString(dot.join('\n'), {format:'svg'});
  return svg.slice(svg.indexOf('<svg')).replace(/<!--[\s\S]*?-->/g,'');
}
async function main() {
  const engine = await viz.instance();
  const graphs = Object.fromEntries(rows.map(r=>[r.name,graph(engine,r)]));
  graphs.all=graph(engine);
  const data = {
    CODE:read('src/reader.js'), CSS:css, LICENCE:escape(read('KATEX-LICENSE.txt')),
    PDF:fs.readFileSync(path.join(target,'blueprint.pdf')).toString('base64'),
    DATA:JSON.stringify({rows, graphs}).replaceAll('<','\\u003c')
  };
  const html = read('src/reader.html').replace(/@@([A-Z]+)@@/g,(_,key)=>data[key]??_);
  fs.writeFileSync(path.join(target,'blueprint.html'), html);
}
main().catch(e=>{console.error(e); process.exitCode=1;});
