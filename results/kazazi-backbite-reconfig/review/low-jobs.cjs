const fs=require('node:fs'), assert=require('node:assert/strict'),path=require('node:path');
const {seq,orbit,decode,layout,code,wordCycle}=require('./coverage.cjs');
function lowJobs(dir){
 const jobs=new Map();
 for(const f of fs.readdirSync(dir).filter(f=>/^k[4-6]-.*\.txt$/.test(f)).sort()){
  const [meta,...keys]=fs.readFileSync(path.join(dir,f),'utf8').trim().split(/\r?\n/);
  const [k,m]=meta.split(' ').map(Number),blocks=layout(k,m);
  for(const key of keys){
   const p=decode(key),id=k+'/'+orbit(p)[0];if(jobs.has(id))continue;
   const start=p.findIndex((v,i)=>!blocks.some(b=>b.includes(v)&&b.includes(p[(i+p.length-1)%p.length])));
   const q=p.slice(start).concat(p.slice(0,start)),word=[];
   for(let j=0;j<q.length;){const i=blocks.findIndex(b=>b.includes(q[j]));word.push((i+1)*(blocks[i][0]===q[j]?1:-1));j+=blocks[i].length;}
   assert.equal(code(m,wordCycle(word,m)),code(m,p));jobs.set(id,[word,m]);
  }
 }return [...jobs.values()];
}
if(require.main===module)fs.writeFileSync(process.argv[3],JSON.stringify(lowJobs(process.argv[2])));
module.exports=lowJobs;
