// Marked templates for the exceptional order 0321. Numerical coordinates
// below are used only to print data. Lean validates the geometry and pivots.
const fs = require('node:fs');
const path = require('node:path');
const read = name=>JSON.parse(fs.readFileSync(path.join(__dirname,'..',name),'utf8'));
const small = read('C4_SHORT_BLOCKS_CERTIFICATES.json');
const base4 = read('C4_BLOCKER_SUBDIVISION_CERTIFICATES.json').profiles[0];
const range=n=>Array.from({length:n},(_,i)=>i);
const rev=p=>[...p].reverse();
const eq=(a,b)=>a.join()===b.join();
const L=xs=>'['+xs.join(',')+']';
const P=xs=>'('+xs.join(',')+')';
const edge=(a,b)=>Math.min(a,b)*64+Math.max(a,b);
const norm=p=>p[0]<p.at(-1)?p:rev(p);
function route(h,c,extra) {
  const opened=p=>p.map((_,i)=>norm(p.slice(i).concat(p.slice(0,i))));
  const E=new Set([...h.map((v,i)=>edge(v,h[(i+1)%h.length])),...c.map((v,i)=>edge(v,c[(i+1)%c.length])),...extra.map(([a,b])=>edge(a,b))]);
  const goals=new Set(opened(c).map(p=>p.join()));
  const queue=opened(h).map(p=>[p,-1]),seen=new Set(queue.map(([p])=>p.join()));
  for(let i=0;i<queue.length;i++) {
    const p=queue[i][0];
    if(goals.has(p.join())) {const result=[];for(let j=i;j>=0;j=queue[j][1])result.unshift(queue[j][0]);return result;}
    for(const a of [p,rev(p)]) for(let j=2;j<a.length;j++) if(E.has(edge(a[0],a[j]))) {
      const next=norm(rev(a.slice(0,j)).concat(a.slice(j))),key=next.join();
      if(!seen.has(key)) {seen.add(key);queue.push([next,i]);}
    }
  }
  throw Error('No route for '+JSON.stringify({h,c,extra}));
}
function pivot(p,q) {
  for(const rp of [false,true])for(const rq of [false,true]){
    const a=rp?rev(p):p,b=rq?rev(q):q;
    for(let j=2;j<a.length;j++)if(eq(rev(a.slice(0,j)).concat(a.slice(j)),b))
      return '.pivot '+j+' '+rp+' '+rq;
  }
  throw Error('Invalid hint');
}
const names=[],out=['import KazaziMarkedRoute','import Mathlib.Tactic.IntervalCases','namespace Kazazi.FourSwitch','set_option maxRecDepth 12000','set_option maxHeartbeats 4000000'];
// fixed cuts are pairs of positions that must remain consecutive; every other
// interval between marks has an independent Nat length, including zero.
function model(name,sizes,arms,fixed,more=[],archived=null) {
  const b=sizes.map((n,i)=>range(n).map(j=>j+sizes.slice(0,i).reduce((x,y)=>x+y,0)));
  const labels=new Set([...b.flatMap(p=>[p[0],p.at(-1)]),...arms.flat(),...fixed.flat(),...more]);
  const mark=[...labels].sort((x,y)=>x-y);
  let last=0;
  const gaps=[],baseMark=[],baseSep=[];
  const chunks=b.map(p=>{
    const part=p.filter(x=>labels.has(x));
    return part.map((x,j)=>{
      const a=mark.indexOf(x);baseMark[a]=last++;
      if(j===part.length-1 || fixed.some(([u,v])=>u===x && v===part[j+1]))return [a,null];
      baseSep.push(last++);
      return [a,gaps.push([a,mark.indexOf(part[j+1])])-1];
    });
  });
  const H=chunks.flat(), C=[chunks[0],chunks[3],chunks[2],chunks[1]].flat();
  const lift=t=>t.flatMap(([a,i])=>i===null?[baseMark[a]]:[baseMark[a],baseSep[i]]);
  const h=lift(H),c=lift(C);
  const aux=arms.map(e=>e.map(x=>mark.indexOf(x)));
  const support=new Set(aux.map(([a,b])=>edge(a,b)));
  for(const t of [H,C])t.forEach(([a,j],i)=>{if(j===null)support.add(edge(a,t[(i+1)%t.length][0]));});
  const baseAux=aux.map(e=>e.map(a=>baseMark[a]));
  const paths=archived||route(h,c,baseAux);
  const turns=paths.slice(1).map((p,i)=>pivot(paths[i],p));
  const tour=t=>L(t.map(([a,j])=>P([a,j===null?'none':'some ('+j+',false)'])));
  out.push('def '+name+' : MarkedRouteModel := {',
    '  marks := '+mark.length+', gaps := '+gaps.length+', cost := 4, enough := by decide',
    '  payload := ⟨'+[L(h),L(c),L(baseAux.map(e=>'s'+P(e))),'.route false',L(paths[0]),L(paths.slice(1).map(L)),L(turns)].join(',')+'⟩',
    '  sourceMarks := '+tour(H)+', targetMarks := '+tour(C),
    '  markedEdges := '+L([...support].map(e=>'s'+P([e>>6,e%64])))+', auxiliaryMarks := '+L(aux.map(P)),
    '  leftMarks := '+L(gaps.map(x=>x[0]))+', rightMarks := '+L(gaps.map(x=>x[1])),
    '  baseMarks := '+L(baseMark)+', baseSeparators := '+L(baseSep)+' }',
    'private theorem '+name+'_geometry : '+name+'.checkGeometry = true := by rfl',
    'private theorem '+name+'_route : '+name+'.payload.check '+name+'.cost = true := by rfl');
  names.push(name);
}
model('shortBlock',[2,3,3,3],[],[[0,1]]);
for(const r of small.central) {
  if(![[0,2],[2,0],[2,2]].some(x=>eq(x,[r.a,r.b])))continue;
  model('central'+r.q+'_'+r.a+r.b,r.sizes,[r.edge],[[0,1],[1,2]],[],r.result.route);
}
// Seven favorable forbidden incidences at each of the two counting centers.
for(const [i,trial] of base4.trials.filter(t=>Array.isArray(t.route)).entries()) {
  const arm=trial.edge;
  const coords=arm.map(v=>[v>>2,v%4]);
  const fixed=coords.filter(([,j])=>j===1||j===2).map(([q,j])=>
    j===1?[4*q,4*q+1]:[4*q+2,4*q+3]);
  model('favorable'+i,[4,4,4,4],[arm],fixed);
}
// Enumerate all coincidences of the consecutive pair with the fixed marks.
const patterns=new Set();
for(const q of range(4)) for(const n of [4,5,6,7,8]) {
  const sizes=[4,4,4,4];sizes[q]=n;
  const off=sizes.slice(0,q).reduce((a,b)=>a+b,0), t=sizes[0]+1;
  for(let j=q<2?2:1;j<=(q<2?n-2:n-3);j++) {
    const u=off+j,v=u+1;
    const arms=(q===0||q===3)?[[1,v],[t,u]]:[[1,u],[t,v]];
    const collision=q<2 && j===n-2?'last':'inside';
    const key=q+'_'+collision;
    if(patterns.has(key))continue;
    patterns.add(key);
    model('growth'+key,sizes,arms,[[0,1],[t-1,t],[u,v]]);
  }
}
out.push('def squareModels : List MarkedRouteModel := '+L(names));
for (const [property,suffix] of [['m.checkGeometry','geometry'],['m.payload.check m.cost','route']]){
  out.push('theorem squareModels_'+suffix+' : squareModels.all (fun m => '+property+') = true := by',
    '  apply List.all_eq_true.mpr','  intro m hm','  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hm',
    '  have hi\' : i < '+names.length+' := hi','  interval_cases i');
  names.forEach(n=>out.push('  · exact '+n+'_'+suffix));
}
out.push('end Kazazi.FourSwitch');
console.log(out.join('\n'));
