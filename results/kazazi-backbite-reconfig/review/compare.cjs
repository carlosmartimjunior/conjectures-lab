const assert=require('node:assert/strict'),path=require('node:path');
const {load,digest}=require('./coverage.cjs');
const dir=process.argv[2],{parts}=load(path.join(dir,'coverage.json')),replay=load(path.join(dir,'replay-partitions.json'));
assert.equal(parts.length,Object.keys(replay).length);
let ordinal=0,after=0;
for(const p of parts){const lines=replay[p.partition];assert.equal(digest(lines),p.postC,'post-circuit set '+p.partition);ordinal+=p.num;after+=lines.length;}
console.log({partitions:parts.length,ordinal,after});
