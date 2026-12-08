'use strict';
const fs=require('node:fs'),path=require('node:path'),crypto=require('node:crypto'),assert=require('node:assert/strict');
const load=f=>JSON.parse(fs.readFileSync(f,'utf8')), seq=n=>Array.from({length:n},(_,i)=>i);
const pos=(p,i)=>p[(i+p.length)%p.length], E=(a,b)=>Math.max(a,b)*4096+Math.min(a,b);
const edges=(p,closed=false)=>new Set((closed?p:p.slice(0,-1)).map((a,i)=>E(a,pos(p,i+1))));
const outside=(p,c)=>p.reduce((v,x,i)=>v+Number(i>0&&!c.has(E(x,p[i-1]))),0);
const digest=a=>crypto.createHash('sha256').update(a.join('\n')+'\n').digest('hex');
const encode=p=>String.fromCharCode(...p.map(i=>65+i));
const decode=s=>Array.from(s,x=>x.charCodeAt(0)-65);
function code(mask,p){
 const a=p.indexOf(0),dir=pos(p,a+1)<pos(p,a-1)?1:-1;
 return mask+':'+encode(seq(p.length).map(j=>pos(p,a+dir*j)));
}
function layout(k,m,l=2){
 let n=0;return seq(k).map(i=>seq(m>>i&1?1:l).map(()=>n++));
}
function wordCycle(w,m,l=2){const B=layout(w.length,m,l);return w.flatMap(x=>x>0?B[x-1]:B[-x-1].slice().reverse());}
// Generate label changes directly by WALKING either physical source cycle.
// Cut after each noncommon edge; the lengths between cuts give the new mask.
function orbit(p){
 const n=p.length,h=seq(n),images=new Set();
 for(const [src,dst] of [[h,p],[p,h]]){
  const other=edges(dst,true);
  for(const dir of [1,-1])for(let start=0;start<n;start++){
   if(other.has(E(src[start],pos(src,start-dir))))continue;
   let mask=0,b=0,len=0;const map=[];
   for(let j=0;j<n;j++){
    const i=(start+dir*j+n)%n,x=src[i];map[x]=j;len++;
    if(!other.has(E(x,pos(src,i+dir)))){if(len===1)mask|=1<<b;len=0;b++;}
   }
   images.add(code(mask,dst.map(x=>map[x])));
  }
 }
 return [...images].sort();
}
function gamma(h,c,k){
 const H=edges(h,true),C=edges(c,true),n=h.length;
 const adj=s=>seq(n).map(i=>seq(n).filter(j=>s.has(E(i,j))));
 const r=adj(new Set([...H].filter(e=>!C.has(e)))),b=adj(new Set([...C].filter(e=>!H.has(e))));
 let best=Infinity;
 function accept(v){
  const a=edges(v,true);
  for(const src of [H,C]){
   const f=new Set(src);for(const e of a){if(!f.delete(e))f.add(e);}
   const g=adj(f);assert(g.every(q=>q.length===2));let comps=0,seen=0;
   for(let j=0;j<n;j++)if(!(seen>>j&1)){comps++;let i=j,last=-1;
    do{seen|=1<<i;const next=g[i][0]===last?g[i][1]:g[i][0];last=i;i=next;}while(i!==j);}
   if(comps<=2){best=Math.min(best,v.length/2);return;}
  }
 }
 function walk(v,seen){
  const i=v.at(-1);
  for(const j of (v.length%2?r:b)[i]){
   if(j===v[0]&&v.length>=4&&v.length%2===0){accept(v);continue;}
   if(j<v[0]||seen>>j&1||v.length>=2*(k-4))continue;
   v.push(j);walk(v,seen|(1<<j));v.pop();
  }
 }
 for(const i of h)walk([i],1<<i);return best;
}
function inflate(p,m,k){
 const B=layout(k,m),D=layout(k,m,3),out=[];
 for(let j=0;j<p.length;j++){
  const i=B.findIndex(b=>b.includes(p[j])),b=B[i],to=D[i];
  if(b.length===1){out.push(to[0]);continue;}
  // append the middle on exactly the WITHIN-block edge, including the wrap.
  out.push(to[p[j]===b[0]?0:2]);if(b.includes(pos(p,j+1)))out.push(to[1]);
 }
 return out;
}
function legalMoves(p,es){
 const out=[];for(const a of [p,p.slice().reverse()])for(let j=2;j<a.length;j++){
  if(es.has(E(a[0],a[j])))out.push(a.slice(0,j).reverse().concat(a.slice(j)));
 }
 return out;
}
// Entire paths are kept for individual persistent witnesses. For bounded
// positive search we retain histories separately (persistence is path-dependent).
function detour(H,C,k,mask,limit=3){
 const union=new Set([...edges(H,true),...edges(C,true)]),blocks=layout(k,mask,3);
 for(let depth=0;depth<=limit;depth++)for(const [src,tgt] of [[H,C],[C,H]]){
  const c=edges(tgt,true);
  function dfs(route){
   const p=route.at(-1),bt=outside(p,c),e=E(p[0],p.at(-1));
   if(route.length===depth+1){
    if(bt>k-3&&!(union.has(e)&&bt+Number(!c.has(e))<=k-1))return;
    const retained=blocks.map(b=>b.length===1?[]:b.slice(1).map((x,j)=>[x,b[j]]).filter(([i,j])=>route.every(q=>edges(q).has(E(i,j)))));
    if(retained.every((l,i)=>blocks[i].length===1||l.length))return {reverse:src===C,route,persistent:retained.map(l=>l[0]||null)};
    return;
   }
   for(const q of legalMoves(p,union)){if(route.some(z=>encode(z)===encode(q)||encode(z)===encode(q.slice().reverse())))continue;
    const got=dfs(route.concat([q]));if(got)return got;}
  }
  for(let i=0;i<src.length;i++){const result=dfs([src.slice(i).concat(src.slice(0,i))]);if(result)return result;}
 }
}
function noArrival(h,c,k){
 const union=new Set([...edges(h,true),...edges(c,true)]),counts=[];
 for(const [src,tgt] of [[h,c],[c,h]]){
  const target=edges(tgt,true),seen=new Set(),queue=[];
  function insert(p){const key=encode(p[0]<p.at(-1)?p:p.slice().reverse());if(!seen.has(key)){seen.add(key);queue.push(p);}}
  for(let j=0;j<src.length;j++)insert(src.slice(j).concat(src.slice(0,j)));
  for(let i=0;i<queue.length;i++){const p=queue[i],e=E(p[0],p.at(-1)),b=outside(p,target);
   assert(b>k-3&&(!union.has(e)||b+Number(!target.has(e))>k-1),'unexpected arrival beyond the bounded search');
   legalMoves(p,union).forEach(insert);
  }counts.push(seen.size);
 }return counts;
}
function parse(f){const lines=fs.readFileSync(f,'utf8').trimEnd().split(/\r?\n/),meta=lines.shift().split(' ').map(Number);return {lines,meta};}
const ten=load('TEN_SWITCH_CENSUS_RESULTS.json'),seven=load('SEVEN_COVERAGE.json');
function exactSmall(dir){
 const archive=new Map();function add(k,m,w,action){
  const p=wordCycle(w,m);for(const s of action?orbit(p):[code(m,p)]){const id=k+'/'+s;assert(!archive.has(id),'overlapping historical orbit');archive.set(id,true);}
 }
 for(const o of load('FOUR_SWITCH_CERTIFICATES.json').classes.filter(o=>o.beta===4))add(4,o.singleton,o.target,false);
 for(const o of load('FIVE_SWITCH_CERTIFICATES.json').rows)add(5,0,o.target,false);
 for(const o of load('FIVE_SWITCH_SHARED_CERTIFICATES.json').rows)add(5,o.mask,o.target,false);
 for(const o of load('SIX_SWITCH_TWO_STEP_CERTIFICATES.json').rows)add(6,0,o.word,false);
 for(const o of seven.orbits)add(7,o.mask,o.word,true);
 const small=[];
 for(const f of fs.readdirSync(dir).filter(f=>f.endsWith('.txt')).sort()){
  const {meta:[k,m,,total],lines}=parse(path.join(dir,f));
  assert.equal(lines.length,total);assert.equal(new Set(lines).size,total);
  const n=2*k-m.toString(2).replace(/0/g,'').length;
  for(const s of lines){
   const p=decode(s);assert.equal(new Set(p).size,n);assert.equal(outside(p.concat(p[0]),edges(seq(n),true)),k);
   if(k===4||k===5||k===7||(k===6&&!m))assert(archive.delete(k+'/'+m+':'+s),'physical ID absent from archive');
  }
  small.push({k,m,total,sha256:digest(lines)});
 }
 assert.equal(archive.size,0,'extra historical physical IDs');return small;
}
function makeHistorical(k,m){
 let entries=[];
 if(k===6&&m){entries=load('SIX_SWITCH_SHARED_CERTIFICATES.json').orbits.map(o=>({w:o.rep,m:o.mask,n:o.orbit_size}));}
 else if(m){entries=ten.frente1_shared_endpoints['k'+k].non_detour_orbits.filter(o=>!o.route_3k).map(o=>({w:o.word_vec,m:o.mask,n:o.count}));}
 else{
 const list=k===8?load('EIGHT_BRIDGE_PROBE_RESULTS.json').k8_probe.orbits:k===9?load('NINE_BRIDGE_CENSUS_RESULTS.json').part1_k9_census.stage_e_hard_orbits:[...ten.frente2b_k10_census.closed_orbits,...ten.frente2b_k10_census.survivors];
 entries=list.map(o=>({w:o.word_vec,m:0,n:o.orbit_size}));
 }
 const map=new Map();for(const e of entries){
  const images=orbit(wordCycle(e.w,e.m));assert.equal(images.length,e.n,'stabilizer weight');assert(!map.has(images[0]));map.set(images[0],e.n);
 }return map;
}
function audit(dir,full,out){
 function inventory(dir,largest,all){
  const expected=new Set();
  for(let k=2;k<=largest;k++)for(let m=0;m<1<<k;m++){
   const images=seq(k).flatMap(i=>[1,k-1].map(d=>seq(k).reduce((v,j)=>v|((m>>j&1)<<((i+d*j)%k)),0)));
   if(all||Math.min(...images)===m)expected.add('k'+k+'-m'+m+'.txt');
  }
  assert.deepEqual(new Set(fs.readdirSync(dir).filter(f=>f.endsWith('.txt'))),expected,'missing census partition');
 }
 inventory(dir,10,false);inventory(full,7,true);
 const small=exactSmall(full),parts=[],certs=[],hard=[],summary={},cache=new Map(),hist=new Map(),found=new Map(),domain={};
 for(const f of fs.readdirSync(dir).filter(f=>f.endsWith('.txt')).sort((a,b)=>a.localeCompare(b,'en',{numeric:true}))){
  const {lines,meta:[k,m,weight,total,exam,neither,num]}=parse(path.join(dir,f));
  const partition=k+'/'+m;assert.equal(num,lines.length);assert.equal(new Set(lines).size,num);
  const s=m.toString(2).replace(/0/g,'').length;
  const slots=summary[k]||=(Array.from({length:k+1},()=>({total:0,first:0,c4:0,cOther:0,d:0,hard:0})));
  const stats=slots[s];stats.total+=total*weight;stats.first+=(total-num)*weight;
  const masks=new Set();for(let i=0;i<k;i++)for(const d of [1,k-1])masks.add(seq(k).reduce((v,j)=>v|((m>>j&1)<<((i+d*j)%k)),0));
  assert.equal(masks.size,weight);
  const key=k+'/'+!!m, compare=(k>=8||k>=6&&m!==0);
  if(compare&&!hist.has(key)){hist.set(key,makeHistorical(k,m));found.set(key,new Map());}
  if(m===0&&k===10){const prev=ten.frente2b_k10_census;assert.equal(exam-neither,prev.r_only_2step);assert.equal(total-2*exam+neither,prev.both_2step);assert.equal(neither-num,prev.e_only);}
  const subsets=new Map();let stageCounts={};for(const line of lines){
   const id=m+':'+line,ck=k+'/'+id;let fate=cache.get(ck);
   if(!fate){const p=decode(line),h=seq(p.length);assert.equal(outside(p.concat(p[0]),edges(h,true)),k);
    const images=orbit(p),rep=images[0],useC=k>=9, r=useC?gamma(h,p,k):Infinity;
    let stage=r===2?'c4':r<Infinity?'cOther':'hard';let proof;
    if(stage==='hard'&&compare&&!(k===6&&m)){
     const c=inflate(p,m,k),hh=seq(c.length);
     proof=detour(hh,c,k,m,3);
     if(proof){stage='d';certs.push({k,m,source:line,orbit:rep,...proof});}
     else hard.push({k,m,source:line,orbit:rep,weight:images.length,exhausted:noArrival(hh,c,k)});
    }
    fate={stage,rep};for(const im of images)cache.set(k+'/'+im,fate);
   }
   const {stage,rep}=fate;stats[stage]+=weight;stageCounts[stage]=(stageCounts[stage]||0)+1;
   if(compare&&stage==='hard'){const mp=found.get(key);mp.set(rep,(mp.get(rep)||0)+weight);}
   if(!subsets.has(stage))subsets.set(stage,[]);subsets.get(stage).push(line);
  }
  parts.push({partition,masks:[...masks].sort((a,b)=>a-b),total,num,forwardUnpruned:exam,neither,sha256:digest(lines),postC:digest([...(subsets.get('d')||[]),...(subsets.get('hard')||[])].sort()),stageCounts,
     hashes:Object.fromEntries([...subsets].map(([s,v])=>[s,digest(v)]))});
 }
 for(const [key,expected] of hist){const actual=found.get(key);
  domain[key]={expected:expected.size,actual:actual.size,missing:[...expected.keys()].filter(s=>!actual.has(s)),extra:[...actual.keys()].filter(s=>!expected.has(s)),badWeight:[...expected.keys()].filter(s=>actual.has(s)&&expected.get(s)!==actual.get(s))};
 }
 for(let k=6;k<=10;k++){for(const row of ten.frente1_shared_endpoints['k'+k].by_s){
  const st=summary[k][row.s];assert.equal(st.total,row.beta_k);assert.equal(st.first,row.stage1_closed);
  assert.equal(st.c4+st.cOther,row.stage_c_closed);
 }}
 for(const row of Object.values(domain))assert(!row.missing.length&&!row.extra.length&&!row.badWeight.length,'hard orbit set or weight mismatch');
 fs.writeFileSync(path.join(out,'coverage.json'),JSON.stringify({small,parts,summary,domain,hard}));
 fs.writeFileSync(path.join(out,'detours.json'),JSON.stringify(certs));
 console.log(JSON.stringify({domain,certificates:certs.length},null,1));
}
if(require.main===module)audit(...process.argv.slice(2));
module.exports={load,seq,pos,E,edges,outside,digest,encode,decode,code,layout,wordCycle,orbit,inflate,legalMoves,detour};

