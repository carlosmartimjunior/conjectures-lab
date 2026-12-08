'use strict';
const fs=require('node:fs'),path=require('node:path'),assert=require('node:assert/strict');
const {load,seq,decode,edges,orbit,wordCycle,layout,inflate,legalMoves,outside,E}=require('./coverage.cjs');
const {checkModel,data,domains,counts}=require('./transport.cjs');
const jobs=require('./low-jobs.cjs');
function partition(rows,mask){
 const k=rows[0].lo.length, cells=[];
 for(let i=0;i<k;i++){
  const base=mask>>i&1?1:2;
  for(const r of rows)assert(r.lo[i]>=base && (base!==1||r.lo[i]===1&&!(r.free>>i&1)),'singleton domain');
  const last=Math.max(...rows.map(r=>r.lo[i]))+1;
  cells.push(base===1?[1]:seq(last-base+1).map(j=>base+j));
 }
 function walk(i,live){
  if(i===k){assert.equal(live.length,1,'gap or overlap of length domains');return;}
  for(const p of cells[i])walk(i+1,live.filter(r=>(r.free>>i&1)?p>=r.lo[i]:p===r.lo[i]));
 }walk(0,rows);
}
function checkStar(d,runTransport=true){
 const starObj=d.star||d;
 const word=d.word_vec||d.word;
 const models=d.models||d.proofs;
 const s=starObj.centers[0],t=starObj.centers[1],n=d.lo.reduce((a,b)=>a+b);
 if(d.n0!==undefined)assert.equal(n,d.n0);
 if(starObj.n0!==undefined)assert.equal(n,starObj.n0);
 assert(s!==t&&[s,t].every(v=>v>=0&&v<n));
 const keys=new Set(),key=es=>es.map(([a,b])=>E(a,b)).sort((a,b)=>a-b).join('/');
 for(const row of models){
  const nums=new Set(row.pattern.flat()),map=[],seps=[],sz=[];let a=0,v=0;
  for(let i=0;i<word.length;i++){
   const from=v;for(let j=0;j<d.lo[i];j++){
    map[a++]=v++;
    if(!(d.free>>i&1)||j!==Math.floor((d.lo[i]-2)/2))continue;
    const types=[40,50,60,70].filter(c=>nums.has(c+i));assert(types.length<=1);assert.equal(nums.has(70+i),nums.has(80+i));
    if(nums.has(40+i))map[40+i]=v++;
    seps.push(v++);
    if(nums.has(60+i)){map[60+i]=v++;seps.push(v++);}
    if(nums.has(70+i)){map[70+i]=v++;map[80+i]=v++;seps.push(v++);}
    if(nums.has(50+i))map[50+i]=v++;
   }sz.push(v-from);
  }
  assert.deepEqual(sz,row.base);
  if(row.separators)assert.deepEqual(seps,row.separators);
  assert.deepEqual(row.edges.map(e=>E(...e)),row.pattern.map(([x,y])=>{assert(map[x]!==undefined&&map[y]!==undefined&&map[x]!==map[y]);return E(map[x],map[y]);}));
  keys.add(key(row.pattern));
  if(runTransport)checkModel(data(word,sz,row.edges),row.proof,seps,word.length,counts.models);
 }
 const has=es=>assert(keys.has(key(es)),'missing positive model');
 const weak=[],free=seq(d.lo.length).filter(i=>d.free>>i&1);
 assert.deepEqual(starObj.growth.map(x=>x[0]),free);
 for(const [i,g,c] of starObj.growth){
  if(g==='one'){assert(c===s||c===t);has([[c,60+i]]);}
  else if(g==='same')has([[s,60+i],[t,60+i]]);
  else{assert(['forward','backward'].includes(g));const f=g==='forward';has([[s,(f?70:80)+i],[t,(f?80:70)+i]]);weak.push([i,f]);}
 }
 const masks=starObj.masks||starObj.weak_masks;
 assert.equal(masks.length,2**weak.length);
 let minSlack=Infinity;
 masks.forEach((r,m)=>{
  const l=new Set(seq(n).filter(i=>i!==s)),h=new Set(seq(n).filter(i=>i!==t));let a=0;
  const idx=r.mask!==undefined?r.mask:r.bits;assert.equal(idx,m);
  weak.forEach(([i,f],j)=>{if(m>>j&1){a++;l.add((f?50:40)+i);h.add((f?40:50)+i);}});
  const sl=r.singles_l||starObj.single[0].filter(x=>l.has(x));
  const sr=r.singles_r||starObj.single[1].filter(y=>h.has(y));
  const pairs=r.pairs||r.matching;
  for(const x of sl){assert(l.delete(x),'left incidence collision or out-of-pool');has([[s,x]]);}
  for(const y of sr){assert(h.delete(y),'right incidence collision or out-of-pool');has([[t,y]]);}
  for(const [x,y] of pairs){assert(l.delete(x)&&h.delete(y),'pair incidence collision or out-of-pool');assert(x<40||y<40||x%10!==y%10,'same-gap boundary pair');has([[s,x],[t,y]]);}
  const slack=sl.length+sr.length+pairs.length-(n-1+a);
  assert(slack>=0,'insufficient Dirac slack');
  if(r.slack!==undefined)assert.equal(slack,r.slack);
  if(r.excess!==undefined)assert.equal(slack,r.excess);
  if(slack<minSlack)minSlack=slack;
 });
 return {models:models.length,masks:masks.length,minSlack};
}
function tiny(dir){
 const out=[];
 for(const f of fs.readdirSync(dir).filter(n=>/^k[23]-.*\.txt$/.test(n))){
  const [head,...lines]=fs.readFileSync(path.join(dir,f),'utf8').trim().split(/\r?\n/),[k,m]=head.split(' ').map(Number);
  for(const key of lines){
   const c=inflate(decode(key),m,k),h=seq(c.length),C=edges(c,true),g=new Set([...C,...edges(h,true)]);
   const q=h.map((_,i)=>[h.slice(i).concat(h.slice(0,i))]),seen=new Set();let proof;
   for(let j=0;j<q.length;j++){
    const rt=q[j],p=rt.at(-1),id=(p[0]<p.at(-1)?p:p.slice().reverse()).join(',');
    if(seen.has(id))continue;seen.add(id);
    if(g.has(E(p[0],p.at(-1)))&&outside(p,C)+Number(!C.has(E(p[0],p.at(-1))))<k){proof={route:{paths:rt}};break;}
    for(const v of legalMoves(p,g))q.push([...rt,v]);
   }
   assert(proof,'no small route');checkModel({h,c,aux:[]},proof,layout(k,m,3).filter(b=>b.length>1).map(b=>b[1]),k,counts.models);out.push({k,m,key,proof});
  }
 }return out;
}
const [dir,full,work]=process.argv.slice(2),low=load(path.join(work,'low.json')),small=tiny(full);
const records=[],id=(w,m)=>w.length+'/'+orbit(wordCycle(w,m))[0];
for(const [word,m] of jobs(dir)){
 const rows=low.filter(r=>String(r.word)===String(word)&&r.lo.reduce((s,v,i)=>s+(v===1?1<<i:0),0)===m);
 assert(rows.length);partition(rows,m);
 for(const r of rows){
  const {pure,star}=r.result;assert(pure||star,'unresolved low domain '+JSON.stringify(r));
  if(star){assert.deepEqual(star.word_vec,word);assert.deepEqual(star.lo,r.lo);assert.equal(star.free,r.free);checkStar(star);}
  else{const sizes=r.lo.map((v,i)=>v+((r.free>>i)&1)),B=[];let v=0;
   for(let i=0;i<sizes.length;i++){if(r.free>>i&1)B.push(v+1);v+=sizes[i];}
   checkModel(data(word,sizes,[]),pure,B,word.length,counts.models);}
 }records.push({id:id(word,m),domains:rows.length,pure:rows.filter(r=>r.result.pure).length,star:rows.filter(r=>r.result.star).length});
}
assert.equal(records.reduce((s,r)=>s+r.domains,0),low.length);
const t=load('TEN_SWITCH_CENSUS_RESULTS.json'),n=load('NINE_BRIDGE_CENSUS_RESULTS.json'),s=load('SEVEN_COVERAGE.json');
const groups=new Map();
const largeStarAudit={certs:0,models:0,masks:0,minSlack:Infinity,negative:[]};
for(const d of domains(t,n,s)){
 const st=checkStar(d,false);
 largeStarAudit.certs++;largeStarAudit.models+=st.models;largeStarAudit.masks+=st.masks;
 if(st.minSlack<largeStarAudit.minSlack)largeStarAudit.minSlack=st.minSlack;
 const w=d.word_vec||d.word,m=d.lo.reduce((a,v,i)=>a+(v===1?1<<i:0),0),z=id(w,m);
 if(!groups.has(z))groups.set(z,[]);const rows=groups.get(z);
 if(rows.length)assert.deepEqual(rows[0].word_vec||rows[0].word,w,'different coordinate systems');
 rows.push(d);
}
// Negative controls on Two-Star occupancy counting (same-gap boundary pair & insufficient slack)
{
 const baseCert=structuredClone(t.frente2b_k10_census.two_star_non_r10[0].cert);
 const badSlack=structuredClone(baseCert);
 badSlack.masks[0].singles_l=[];badSlack.masks[0].singles_r=[];badSlack.masks[0].pairs=[];
 assert.throws(()=>checkStar(badSlack,false),/insufficient Dirac slack/);
 largeStarAudit.negative.push('insufficient Dirac slack');
 const badGap=structuredClone(baseCert);
 const occMask=badGap.masks.find(r=>r.a>=1);
 const wi=badGap.growth.findIndex(g=>g[1]==='forward'||g[1]==='backward');
 const bi=badGap.growth[wi][0],fwd=badGap.growth[wi][1]==='forward';
 const mBad=badGap.masks[1<<wi];
 const xCode=fwd?50+bi:40+bi,yCode=fwd?40+bi:50+bi;
 mBad.singles_l=mBad.singles_l.filter(x=>x!==xCode);
 mBad.singles_r=mBad.singles_r.filter(y=>y!==yCode);
 mBad.pairs=mBad.pairs.filter(([x,y])=>x!==xCode&&y!==yCode);
 mBad.pairs.push([xCode,yCode]);
 assert.throws(()=>checkStar(badGap,false),/same-gap boundary pair/);
 largeStarAudit.negative.push('same-gap boundary pair');
}
const expected=new Set();
for(const e of s.orbits.filter(e=>!e.route&&!e.bridge))expected.add(id(e.word,e.mask));
for(const e of [...load('EIGHT_BRIDGE_PROBE_RESULTS.json').k8_probe.orbits,...n.part1_k9_census.stage_e_hard_orbits].filter(e=>!e.closed))expected.add(id(e.word_vec,0));
for(const e of t.frente2b_k10_census.survivors)expected.add(id(e.word_vec,0));
for(const k of [7,8,9,10])for(const e of t.frente1_shared_endpoints['k'+k].non_detour_orbits.filter(e=>!e.route_3k&&!e.bridge_3k))expected.add(id(e.word_vec,e.mask));
assert.deepEqual(new Set(groups.keys()),expected);
for(const [z,rows] of groups)partition(rows,rows[0].lo.reduce((a,v,i)=>a+(v===1?1<<i:0),0));
const report={small,low:records,large:[...groups].map(([key,r])=>[key,r.length]),largeStarAudit,transport:counts};
fs.writeFileSync(path.join(work,'domains.json'),JSON.stringify(report));console.log(JSON.stringify({small:small.length,low:low.length,large:groups.size,largeStarAudit,transport:counts}));
