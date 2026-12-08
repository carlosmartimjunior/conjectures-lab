'use strict';
const fs=require('node:fs'),assert=require('node:assert/strict');
const {load,seq,E,edges,outside,decode,inflate,layout,legalMoves,orbit,wordCycle}=require('./coverage.cjs');
const eq=(x,y)=>x.length===y.length&&(x.every((a,j)=>a===y[j])||x.every((a,j)=>a===y.at(-j-1)));
const diff=(a,b)=>[...a].filter(e=>!b.has(e)).length;
function step(p,q,g){return eq(p,q)||legalMoves(p,g).some(x=>eq(x,q));}
function labels(sizes){let v=0;return sizes.map(n=>seq(n).map(()=>v++));}
function data(w,sz,aux){
 const B=labels(sz),h=B.flat(),c=w.flatMap(x=>x>0?B[x-1]:B[-x-1].slice().reverse());
 return {h,c,aux:aux.map(e=>e.slice())};
}
function support(o){return new Set([...edges(o.h,true),...edges(o.c,true),...o.aux.map(e=>E(...e))]);}
const counts={models:0,bridges:0,routes:0,mixed:0,contractions:0,subdivisions:0,fiberMoves:0,negative:[],depth10:{}};
function readProof(p){
 if(p.bridge)return {bridge:true,paths:p.bridge.paths||[p.bridge.left,p.bridge.right],rev:false};
 return {bridge:false,paths:p.route.paths||p.route.path,rev:p.route.dir?p.route.dir==='C->H':p.route.reverse};
}
function validate(o,x,k){
 const H=edges(o.h,true),C=edges(o.c,true),g=support(o),n=o.h.length,V=new Set(o.h);
 assert.equal(diff(H,C),k,'beta');for(const p of x.paths){assert.equal(p.length,n);assert.equal(new Set(p).size,n);assert(p.every(i=>V.has(i))&&!diff(edges(p),g),'path support');}
 if(x.bridge){
  assert(outside(x.paths[0],H)<=k-3&&outside(x.paths.at(-1),C)<=k-3,'bridge sides');
  for(let i=1;i<x.paths.length;i++)assert(diff(edges(x.paths[i-1]),edges(x.paths[i]))<=k-4,'bridge jump');
 }else{
  const [a,b]=x.rev?[C,H]:[H,C],p=x.paths.at(-1),close=E(p[0],p.at(-1));
  assert(!outside(x.paths[0],a),'opening');assert(a.has(E(x.paths[0][0],x.paths[0].at(-1))),'opening closure');
  for(let i=1;i<x.paths.length;i++)assert(step(x.paths[i-1],x.paths[i],g),'invalid pivot');
  assert(outside(p,b)<=k-3||g.has(close)&&outside(p,b)+Number(!b.has(close))<k,'arrival');
 }
}
function sub(p,a,b,z,closed=false){
 const i=p.indexOf(a),j=p.indexOf(b);
 if(Math.abs(i-j)===1){const t=p.slice();t.splice(Math.max(i,j),0,z);return t;}
 if(closed){assert(i*j===0&&i+j===p.length-1);return p.concat(z);}
 assert(i===0||i===p.length-1,'absent edge at a degree-two vertex');return i===0?[z,...p]:[...p,z];
}
function otherLift(p,a,b,z){
 if(E(p[0],p.at(-1))!==E(a,b))return null;
 return sub(p,b,a,z);
}
function checkModel(o,proof,seps,k,seed){
 let x=readProof(proof);validate(o,x,k);counts.models++;counts[x.bridge?'bridges':'routes']++;
 const orig=support(o),n=o.h.length;
 const intervals=seps.map(z=>{
  assert(o.h.includes(z)&&o.c.includes(z)&&!o.aux.some(e=>e.includes(z)),'separator touched by auxiliary');
  const nb=o.h.filter(j=>j!==z&&orig.has(E(z,j)));assert.equal(nb.length,2,'separator degree');
  assert(nb.every(v=>edges(o.c,true).has(E(z,v))&&!seps.includes(v)),'marked interval');return [z,nb[0],nb[1]];
 });
 if(!intervals.length)return;
 let fresh=n;
 const order=seed%2?intervals.slice().reverse():intervals;
 for(const [idx,[sep,left,right]] of order.entries()){
  const len=[0,1,3,0,2][(idx+seed)%5];
  if(!len){
   const filter=p=>p.filter(i=>i!==sep);
   o={...o,h:filter(o.h),c:filter(o.c)};x={...x,paths:x.paths.map(filter)};counts.contractions++;continue;
  }
  let a=sep,b=left;
  for(let j=1;j<len;j++){
   const z=fresh++,old=x.paths,newPaths=old.map(p=>sub(p,a,b,z));
   o={...o,h:sub(o.h,a,b,z,true),c:sub(o.c,a,b,z,true)};
   if(!x.bridge){
    const g=support(o),joined=[newPaths[0]];
    for(let i=1;i<old.length;i++){
     if(!step(joined.at(-1),newPaths[i],g)){
      const u=otherLift(old[i-1],a,b,z),v=otherLift(old[i],a,b,z);
      const fixes=[[u],[v],[u,v]].filter(ls=>ls.every(Boolean));
      const route=fixes.find(ls=>[...ls,newPaths[i]].every((q,j)=>step(j?ls[j-1]:joined.at(-1),q,g)));
      assert(route,'lift fibers are disconnected');joined.push(...route);counts.fiberMoves+=route.length;
     }joined.push(newPaths[i]);
    }x={...x,paths:joined};
   }else{
    for(let i=1;i<old.length;i++)assert(diff(edges(newPaths[i-1]),edges(newPaths[i]))<=diff(edges(old[i-1]),edges(old[i])),'simultaneous bridge lift');
    x={...x,paths:newPaths};
   }counts.subdivisions++;a=z;
  }
 }
 validate(o,x,k);counts.mixed++;
}
function oddSeps(k,m){return layout(k,m,3).filter(b=>b.length===3).map(b=>b[1]);}
function starSeparators(lo,free,pattern){
 let v=0,z=[];const codes=new Set(pattern.flat());
 for(let i=0;i<lo.length;i++)for(let j=0;j<lo[i];j++){
  v++;if(!(free>>i&1)||j!==Math.floor((lo[i]-2)/2))continue;
  if(codes.has(40+i)){v++;z.push(v++);}else if(codes.has(50+i)){z.push(v++);v++;}
  else if(codes.has(60+i)){z.push(v++);v++;z.push(v++);}
  else if(codes.has(70+i)){assert(codes.has(80+i));z.push(v++);v+=2;z.push(v++);}
  else z.push(v++);
 }return z;
}
function domains(t,n,s){
 const res=[...s.domains,...n.part3_unified_two_star,...Object.values(t.frente2a_rk_all_lengths).flatMap(d=>d.domains.map(x=>x.cert)),...t.frente2b_k10_census.two_star_non_r10.map(x=>x.cert)];
 for(const key of ['k9','k10'])res.push(...t.frente1_shared_endpoints[key].two_star_shared_survivors.map(x=>x.cert));
 return res;
}
function assertSameInventory(required,rows){
 const ids=rows.map(x=>x.orbit);assert.equal(new Set(ids).size,ids.length,'duplicate orbit');
 assert.deepEqual(ids.slice().sort(),required.slice().sort(),'omitted orbit');
}
function exactMask(k,mask,line){
 const h=seq(line.length),p=decode(line),c=edges(p,true);
 const B=layout(k,mask);assert.equal(B.flat().length,h.length,'singleton mask');
 assert(B.every(b=>b.length===1||c.has(E(b[0],b[1])))&&diff(edges(h,true),c)===k,'singleton mask');
}
function disjoint(m){
 const a=new Set(),b=new Set();function put(s,i){assert(!s.has(i),'auxiliary incidence collision');s.add(i);}
 for(const x of m.singles_l)put(a,x);for(const y of m.singles_r)put(b,y);
 for(const [x,y] of m.pairs){put(a,x);put(b,y);}
}
function reject(label,fn,reason){assert.throws(fn,reason);counts.negative.push(label);}
function main(){
 const dir=process.argv[2],t=load('TEN_SWITCH_CENSUS_RESULTS.json'),n=load('NINE_BRIDGE_CENSUS_RESULTS.json'),s=load('SEVEN_COVERAGE.json');
 let id=0;for(const d of domains(t,n,s)){
  const word=d.word_vec||d.word,models=d.models||d.proofs;assert(Array.isArray(word));
  for(const m of models){const zs=starSeparators(d.lo,d.free,m.pattern);if(m.separators)assert.deepEqual(zs,m.separators);
   checkModel(data(word,m.base,m.edges),m.proof,zs,word.length,id++);}
  if(d.masks)d.masks.forEach(disjoint);
 }
 const steps=load(pathJoin(dir,'detours.json')),cov=load(pathJoin(dir,'coverage.json'));
 for(const e of steps){
  const {k,m,source,route,persistent}=e,c=inflate(decode(source),m,k),h=seq(c.length);
  exactMask(k,m,source);for(const en of persistent)if(en)assert(route.every(p=>edges(p).has(E(...en))),'route persistence');
  const o={h,c,aux:[]};checkModel(o,{route:{paths:route,reverse:e.reverse}},oddSeps(k,m),k,id++);
  if(k===10&&!m)counts.depth10[route.length-1]=(counts.depth10[route.length-1]||0)+1;
 }
 // Every seven-cut pure-support record, including projected shared-tip routes.
 for(const e of s.orbits){
  if(!e.bridge&&!e.route)continue;
  const o=data(e.word,layout(7,e.mask,3).map(b=>b.length),[]);checkModel(o,e,oddSeps(7,e.mask),7,id++);
 }
 // Every later residual bridge, including both paths in the same edited graph.
 for(const [k,records] of [[8,load('EIGHT_BRIDGE_PROBE_RESULTS.json').k8_probe.orbits],[9,n.part1_k9_census.stage_e_hard_orbits],[10,t.frente2b_k10_census.closed_orbits]]){
  for(const r of records){const paths=r.witness_paths||r.witness_paths_3k||r.paths_3k;if(!paths)continue;
   checkModel(data(r.word_vec,Array(k).fill(3),[]),{bridge:{paths}},oddSeps(k,0),k,id++);}
 }
 for(let k=7;k<=10;k++)for(const r of t.frente1_shared_endpoints['k'+k].non_detour_orbits){
  if(r.bridge_3k)checkModel(data(r.word_vec,layout(k,r.mask,3).map(b=>b.length),[]),{bridge:{paths:r.bridge_3k.paths_3k}},oddSeps(k,r.mask),k,id++);
 }
 const rows=cov.hard.filter(e=>e.k===10&&!e.m),required=[...t.frente2b_k10_census.closed_orbits,...t.frente2b_k10_census.survivors].map(r=>orbit(wordCycle(r.word_vec,0))[0]);assertSameInventory(required,rows);
 reject('omitted orbit',()=>assertSameInventory(required,structuredClone(rows).slice(1)),/omitted orbit/);
 const row=structuredClone(steps.find(r=>r.m));row.m^=1;reject('changed mask',()=>exactMask(row.k,row.m,row.source),/singleton mask/);
 const e=steps[0],c=inflate(decode(e.source),e.m,e.k),g=support({h:seq(c.length),c,aux:[]});
 const p=e.route[0],q=e.route[1],added=[...edges(q)].filter(v=>!edges(p).has(v));
 assert.equal(added.length,1);
 function verifyPivot(p,q,active,pivot){
  const a=p[0]===active?p:p.slice().reverse(),j=a.indexOf(pivot);
  assert(a[0]===active&&j>=2&&g.has(E(active,pivot))&&eq(a.slice(0,j).reverse().concat(a.slice(j)),q),'invalid pivot');
 }
 let move;
 for(const a of [p,p.slice().reverse()])for(let j=2;j<a.length;j++)
  if(E(a[0],a[j])===added[0]&&eq(a.slice(0,j).reverse().concat(a.slice(j)),q))move={active:a[0],pivot:a[j],forbidden:a[1]};
 assert(move);verifyPivot(p,q,move.active,move.pivot);
 const badMove=structuredClone(move);badMove.pivot=badMove.forbidden;
 reject('invalid pivot',()=>verifyPivot(p,q,badMove.active,badMove.pivot),/invalid pivot/);
 const badRoute=structuredClone(e.route);badRoute[1]=badRoute[1].slice();const tmp=badRoute[1][0];badRoute[1][0]=badRoute[1][1];badRoute[1][1]=tmp;
 reject('corrupted route step in validate',()=>validate({h:seq(c.length),c,aux:[]},{bridge:false,paths:badRoute,rev:e.reverse},e.k),/path support|invalid pivot/);
 const mask=structuredClone(t.frente2b_k10_census.two_star_non_r10[0].cert.masks[0]);mask.singles_l.push(mask.singles_l[0]);
 reject('auxiliary collision',()=>disjoint(mask),/auxiliary incidence collision/);
 fs.writeFileSync(pathJoin(dir,'transport.json'),JSON.stringify(counts));console.log(JSON.stringify(counts));
}
const pathJoin=require('node:path').join;
if(require.main===module)main();
module.exports={checkModel,data,domains,counts};

