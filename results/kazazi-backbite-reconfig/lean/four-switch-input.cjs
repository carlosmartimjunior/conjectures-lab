// Convert the project archives to transparent Lean literals. Every pivot/plan
// below is a hint, accepted only by the corresponding kernel check.
const fs = require('node:fs');
const path = require('node:path');
const assert = require('node:assert/strict');
const read = file => JSON.parse(fs.readFileSync(path.join(__dirname, '..', file), 'utf8'));
const catalog = read('FOUR_SWITCH_CERTIFICATES.json');
const transfers = read('FOUR_SWITCH_TRANSFERS.json');
const short = read('C4_SHORT_BLOCKS_CERTIFICATES.json');
const perms = ['123','132','213','231','312','321'];
const token = n => 2*(Math.abs(n)-1) + Number(n < 0);
const slot = s => 2*Number(s.slice(1)) + Number(s[0] === 'R');
const eq = (a,b) => JSON.stringify(a) === JSON.stringify(b);
const rev = a => [...a].reverse();
const orient = (p,b) => b ? rev(p) : p;
const flip = p => rev(p).map(t => t^1);
const pair = (a,b) => a < b ? [a,b] : [b,a];
const range = n => Array.from({length:n}, (_,i)=>i);
const list = a => '['+a.join(',')+']';
const tuple = a => '('+a.join(',')+')';
const method = {monotone:'direct',two_switches:'intermediate',disjoint_C4:'squares'};
const out = [];
const emit = s => out.push(s);
const source=[0,2,4,6];
const merge=(m,t)=>m & (1<<(t>>1)) ? t & ~1 : t;
const expand=(m,w)=>w.flatMap(t=>merge(m,t)===merge(m,t^1)?[merge(m,t)]:[t,t^1]);
function findPlan(r) {
  const m=r.singleton;
  const c=r.certificate;
  const target = r.target.map(token);
  const blue=target.map((t,i)=>pair(merge(m,t^1),merge(m,target[(i+1)%4])));
  const dense=expand(m,source);
  const edge=(labels)=>pair(...labels.map(slot));
  const steps = c ? c.steps.map(s=>edge(s.insert)) : null;
  const mid = r.intermediates?.[0];
  const desired = mid ? mid.route.slice(0,2).map(p=>p.map(v=>dense[v])) : null;
  for(const i of range(4)) for(const rs of [false,true]) {
    const rotated=source.slice(i).concat(source.slice(0,i));
    const start=rs?flip(rotated):rotated;
    for(const j of [1,2,3]) {
      const e=pair(merge(m,start[0]),merge(m,start[j]));
      if(!blue.some(x=>eq(x,e)) || (steps && !eq(e,steps[0]))) continue;
      if(desired && ![desired[0],rev(desired[0])].some(p=>eq(p,expand(m,start)))) continue;
      const next=flip(start.slice(0,j)).concat(start.slice(j));
      if(mid) {
        if(![desired[1],rev(desired[1])].some(p=>eq(p,expand(m,next)))) continue;
        const f=pair(merge(m,next[0]),merge(m,next.at(-1)^1));
        if(blue.some(x=>eq(x,f))) return {e,f,i,rs,j,second:'none'};
      } else for(const rv of [false,true]) {
        const after=rv?flip(next):next;
        for(const k of [1,2,3]) {
          const f=pair(merge(m,after[0]),merge(m,after[k]));
          const before=merge(m,after[k-1]^1);
          const cut=pair(before,merge(m,after[k]));
          if(eq(f,steps[1]) && eq(cut,edge(c.steps[1].cut))
             && eq(pair(merge(m,start[j-1]^1),merge(m,start[j])),edge(c.steps[0].cut)))
            return {e,f,i,rs,j,second:'(some ('+rv+','+k+'))'};
        }
      }
    }
  }
  throw Error('No archived plan for '+r.id);
}
function pivot(p,q) {
  for(const rp of [false,true]) for(const rq of [false,true]) {
    const a=orient(p,rp),b=orient(q,rq);
    for(let j=2;j<a.length;j++) if(eq(rev(a.slice(0,j)).concat(a.slice(j)),b))
      return '.pivot '+j+' '+rp+' '+rq;
  }
  throw Error('Not a rotation');
}
function payload(name,h,c,aux,route) {
  const n=h.length;
  const turns=route.slice(1).map((p,i)=>pivot(route[i],p));
  emit('def '+name+' : TwoStarPayload '+n+' := ⟨'+list(h)+','+list(c)+','+
    list(aux.map(e=>'s'+tuple(e)))+',.route false,'+list(route[0])+','+
    list(route.slice(1).map(list))+','+list(turns)+'⟩');
  emit('theorem '+name+'_checked : '+name+'.check 4 = true := by rfl');
}
emit('import KazaziFourWords\n\nnamespace Kazazi.FourSwitch\n\nset_option maxRecDepth 10000\nset_option maxHeartbeats 6000000');
emit('def archiveRow : Nat → Row');
for(const r of catalog.classes) emit('| '+r.id+' => ⟨'+r.id+','+r.singleton+','+list(r.target.map(token))+',.'+(method[r.method]||'smaller')+'⟩');
emit('| _ => default');
emit('def archiveHint : Nat → Option Hint');
const regular=catalog.classes.filter(r=>r.certificate||r.intermediates?.length);
for(const r of regular) {
  const p=findPlan(r);
  emit('| '+r.id+' => some ⟨'+tuple(p.e)+','+tuple(p.f)+',⟨'+
    [p.i,p.rs,p.j,p.second].join(',')+'⟩⟩');
}
emit('| _ => none');
emit('def archiveLayout (m : Nat) : List (Nat × Nat) := match m with');
for(const m of range(16)) {
  const layouts=catalog.layouts.filter(r=>r.singleton===m);
  assert(layouts.every((r,i)=>perms[i>>3]===r.order.join('') && (i%8)===r.mask));
  emit('| '+m+' => '+list(layouts.map(r=>tuple([r.id,r.beta]))));
}
emit('| _ => []');
emit('def archiveTransfers : List (Nat × Nat × Nat × Nat × Bool) := '+list(transfers.collapsed.map(r=>
  tuple([r.singleton,perms.indexOf(r.order.join('')),r.mask,r.id,r.transfer===null]))));
for(const r of catalog.classes.filter(r=>r.beta===4)) {
  const m=r.singleton, labels=expand(m,source);
  const base=w=>expand(m,w.map(token)).map(v=>labels.indexOf(v));
  let route;
  if(r.certificate) route=r.certificate.words.map(base);
  else if(r.intermediates.length) route=r.intermediates[0].route.slice(0,2);
  else route=short.originals.find(x=>eq(x.sizes,[2,2,2,2])).result.route;
  payload('base'+r.id,range(labels.length),base(r.target),[],route);
}
// One table indexes each base proof together with its link to the exact row.
emit('def archiveBase : Nat → Option ((n : Nat) × TwoStarPayload n)');
for(const r of catalog.classes.filter(r=>r.beta===4))
  emit('| '+r.id+' => some ⟨_,base'+r.id+'⟩');
emit('| _ => none');
emit('theorem archiveBase_checked {id n} {p : TwoStarPayload n} (h : archiveBase id = some ⟨n,p⟩) : p.check 4 = true := by\n  unfold archiveBase at h\n  split at h <;> cases h');
for(const r of catalog.classes.filter(r=>r.beta===4)) emit('  · exact base'+r.id+'_checked');
emit('end Kazazi.FourSwitch');
console.log(out.join('\n'));
