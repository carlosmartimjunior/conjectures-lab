'use strict';

const path = require('node:path');
const root = path.resolve(__dirname, '..');
process.chdir(root);
const { domains } = require('../review/transport.cjs');
const load = (name) => require(path.join(root, name));

function convert(domain) {
  const star = domain.star || domain;
  const [leftCenter, rightCenter] = star.centers;
  const growth = star.growth;
  const growthIndex = new Map(growth.map(([block], index) => [block, index]));
  const weak = growth.filter(([, rule]) => rule === 'forward' || rule === 'backward');
  const weakIndex = new Map(weak.map(([block], index) => [block, index]));
  const arms = (side, code) => {
    if (code < 40) return { side, tag: 0, i: code };
    const tag = Math.floor(code / 10) - 3;
    const i = (tag < 3 ? weakIndex : growthIndex).get(code % 10);
    if (i === undefined || tag < 1 || tag > 5) throw Error('unknown slot ' + code);
    return { side, tag, i };
  };
  const encodeEdge = ([a, b]) => {
    const sides = [];
    for (const [center, side] of [[leftCenter, false], [rightCenter, true]]) {
      if (a === center) sides.push(arms(side, b));
      if (b === center) sides.push(arms(side, a));
    }
    if (!sides.length) throw Error('model edge has no center');
    return sides;
  };
  const models = (domain.models || domain.proofs).flatMap(({ pattern }) =>
    pattern.reduce((out, edge) => out.flatMap(p => encodeEdge(edge).map(arm => [...p, arm])), [[]])
  );
  const rows = (star.masks || star.weak_masks).map(row => {
    const mask = row.mask ?? row.bits;
    const inPool = (side, code) => {
      if (code < 40) return code !== (side ? rightCenter : leftCenter);
      const index = weakIndex.get(code % 10);
      if (index === undefined || ((mask >> index) & 1) === 0) return false;
      const firstSide = weak[index][1] === 'forward';
      return code < 50 ? side === firstSide : side !== firstSide;
    };
    const left = row.singles_l || star.single[0].filter(code => inPool(false, code));
    const right = row.singles_r || star.single[1].filter(code => inPool(true, code));
    return {
      mask,
      candidates: [
        ...left.map(x => [arms(false, x)]),
        ...right.map(y => [arms(true, y)]),
        ...(row.pairs || row.matching).map(([x, y]) => [arms(false, x), arms(true, y)])
      ]
    };
  });
  const ruleCode = ([, rule, center]) => {
    if (rule === 'one') return center === leftCenter ? 0 : 1;
    if (rule === 'same') return 2;
    if (rule === 'forward') return 3;
    if (rule === 'backward') return 4;
    throw Error('unknown growth rule ' + rule);
  };
  return { anchors: domain.lo.reduce((a, b) => a + b, 0), lengthFloor: domain.lo,
    freeBlocks: growth.map(([block]) => block), leftCenter, rightCenter,
    growth: growth.map(ruleCode), models, rows };
}

if (require.main === module) {
  const historical = domains(load('TEN_SWITCH_CENSUS_RESULTS.json'),
    load('NINE_BRIDGE_CENSUS_RESULTS.json'), load('SEVEN_COVERAGE.json'));
  const small = load('review/low.json').flatMap(row => row.result.star ? [row.result.star] : []);
  for (const cert of [...historical, ...small]) process.stdout.write(JSON.stringify(convert(cert)) + '\n');
}

module.exports = { convert };

