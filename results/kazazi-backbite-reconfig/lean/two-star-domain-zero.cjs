'use strict';

const assert = require('node:assert/strict');
const { convert } = require('./two-star-input.cjs');
const { domains } = require('../review/transport.cjs');
const load = name => require('../' + name);
const domain = domains(load('TEN_SWITCH_CENSUS_RESULTS.json'),
  load('NINE_BRIDGE_CENSUS_RESULTS.json'), load('SEVEN_COVERAGE.json'))[0];
const cert = convert(domain);

const range = n => Array.from({ length: n }, (_, i) => i);
const list = (items, render = String) => '[' + items.map(render).join(',') + ']';
const pair = ([a, b]) => '(' + a + ',' + b + ')';
const edge = ([a, b]) => 's' + pair([a,b]);
const mark = ({ tag, i }) => {
  const name = ['anchor', 'first', 'last', 'interior', 'consecutive', 'consecutive'][tag];
  return '.' + name + ' ' + i + (tag >= 4 ? ' ' + (tag === 5) : '');
};
const arm = a => pair([a.side, mark(a)]);
const key = k => list(k, arm);
const rules = ['.one false', '.one true', '.same', '.forward', '.backward'];
const candidates = cert.rows.flatMap(row => row.candidates);
const occurrence = k => candidates.filter(c => JSON.stringify(c) === JSON.stringify(k) ||
  JSON.stringify(c.slice().reverse()) === JSON.stringify(k)).length;
const occurrences = cert.models.map(occurrence);

const edgeCode = ([a,b]) => a < b ? a + ':' + b : b + ':' + a;
const cycleEdges = p => p.map((a,i) => edgeCode([a,p[(i+1)%p.length]]));
const equalPath = (a,b) => a.length === b.length && a.every((x,i) => x === b[i]);

function verifyTurn(source, target, allowed) {
  if (equalPath(source, target)) return '.same';
  for (const rp of [false,true]) {
    const p = rp ? source.slice().reverse() : source;
    for (const rq of [false,true]) {
      const q = rq ? target.slice().reverse() : target;
      for (let j = 2; j < p.length; j++) {
        if (allowed.has(edgeCode([p[0],p[j]])) &&
            equalPath(p.slice(0,j).reverse().concat(p.slice(j)),q)) {
          return '.pivot ' + j + ' ' + rp + ' ' + rq;
        }
      }
    }
  }
  throw Error('archived route has no matching pivot');
}

function baseProof(p, allowed) {
  const archive = p.bridge || p.route;
  const paths = archive.paths || archive.path || [archive.left, archive.right];
  const kind = p.bridge ? '.bridge' : '.route ' + Boolean(archive.reverse);
  const turns = p.bridge ? [] : paths.slice(1).map((q,i) => verifyTurn(paths[i],q,allowed));
  return [kind, list(paths[0]), list(paths.slice(1), p => list(p)), list(turns)];
}

function translateModel(entry) {
  const codes = new Set(entry.pattern.flat());
  const label = new Map();
  const anchors = [];
  const separators = [];
  const gapEndpoints = [];
  const blocks = [];
  const extras = [];
  let shape = '.plain';
  let v = 0;
  for (let b = 0; b < 7; b++) {
    const left = v++;
    anchors.push(left);
    label.set(2*b, left);
    const block = [left];
    const putMark = code => {
      const current = v++;
      label.set(code, current);
      extras.push(current);
      block.push(current);
    };
    const putGap = () => {
      gapEndpoints.push([block.at(-1), v+1]);
      separators.push(v);
      block.push(v++);
    };
    if (codes.has(40+b)) { shape = '.first ' + b; putMark(40+b); }
    putGap();
    if (codes.has(60+b)) { shape = '.interior ' + b; putMark(60+b); putGap(); }
    if (codes.has(70+b)) {
      shape = '.consecutive ' + b;
      putMark(70+b); putMark(80+b); putGap();
    }
    if (codes.has(50+b)) { shape = '.last ' + b; putMark(50+b); }
    anchors.push(v);
    label.set(2*b+1, v);
    block.push(v++);
    blocks.push(block);
  }
  assert.deepEqual(blocks.map(b => b.length), entry.base);
  const marks = anchors.concat(extras);
  const left = gapEndpoints.map(([a]) => marks.indexOf(a));
  const right = gapEndpoints.map(([,b]) => marks.indexOf(b));
  const source = blocks.flat();
  const target = domain.word.flatMap(b => b > 0 ? blocks[b-1] : blocks[-b-1].slice().reverse());
  const aux = entry.pattern.map(([a,b]) => [label.get(a),label.get(b)]);
  const allowed = new Set([...cycleEdges(source),...cycleEdges(target),...aux.map(edgeCode)]);
  const normalized = e => e.slice().sort((a,b) => a-b);
  assert.deepEqual(aux.map(normalized), entry.edges.map(normalized));
  const markedAux = aux.map(e => e.map(v => marks.indexOf(v)));
  const seams = (p) => p.flatMap((a,i) => {
    const b = p[(i+1) % p.length];
    return marks.includes(a) && marks.includes(b) ? [[marks.indexOf(a),marks.indexOf(b)]] : [];
  });
  const decorate = p => p.flatMap((a,i) => {
    if (!marks.includes(a)) return [];
    const j = separators.indexOf(p[(i+1) % p.length]);
    return [pair([marks.indexOf(a), j < 0 ? 'none' :
      'some ' + pair([j, gapEndpoints[j][1] === a])])];
  });
  const blockTokens = blocks.map(b => b.map(x => marks.includes(x) ? '.inl ' + marks.indexOf(x) :
    '.inr ' + pair([separators.indexOf(x),false])));
  const aliases = convert({ ...domain, proofs: [entry] }).models;
  return [
    '  { keys := ' + list(aliases, key),
    '    split := ' + shape,
    '    payload := ⟨' + [list(source), list(target), list(entry.edges, edge), ...baseProof(entry.proof, allowed)].join(',\n      ') + '⟩',
    '    sourceMarks := ' + list(decorate(source)),
    '    targetMarks := ' + list(decorate(target)),
    '    blockTokens := ' + list(blockTokens, b => list(b)),
    '    markedEdges := ' + list(seams(source).concat(seams(target), markedAux), edge),
    '    auxiliaryMarks := ' + list(markedAux, pair),
    '    leftMarks := ' + list(left),
    '    rightMarks := ' + list(right),
    '    baseMarks := ' + list(marks),
    '    baseSeparators := ' + list(separators) + ' }'
  ].join('\n');
}

const models = domain.proofs.map(translateModel);
if (process.argv.includes('--counts')) {
  console.log(JSON.stringify({ rows: cert.rows.length, models: models.length, keys: cert.models.length,
    boundary: occurrences.filter(n => n > 0).length, occurrences, candidates: candidates.length }));
} else {
  const line = [
    '/- Generated from SEVEN_COVERAGE.json by lean/two-star-domain-zero.cjs. -/',
    'import KazaziTwoStarPayload',
    'import KazaziTwoStar',
    '',
    'namespace Kazazi',
    '',
    'inductive DomainZeroSplit',
    '  | plain',
    '  | first (block : Fin 7)',
    '  | last (block : Fin 7)',
    '  | interior (block : Fin 7)',
    '  | consecutive (block : Fin 7)',
    '  deriving DecidableEq, Repr',
    '',
    'abbrev DomainZeroSplit.extraMarks : DomainZeroSplit → Nat',
    '  | .plain => 0',
    '  | .consecutive _ => 2',
    '  | _ => 1',
    '',
    'abbrev DomainZeroSplit.gaps : DomainZeroSplit → Nat',
    '  | .interior _ | .consecutive _ => 8',
    '  | _ => 7',
    '',
    'structure DomainZeroModel where',
    '  keys : List (List TwoStarArm)',
    '  split : DomainZeroSplit',
    '  payload : TwoStarPayload (14 + split.extraMarks + split.gaps)',
    '  sourceMarks : List (DecoratedMark (Fin (14 + split.extraMarks)) split.gaps)',
    '  targetMarks : List (DecoratedMark (Fin (14 + split.extraMarks)) split.gaps)',
    '  blockTokens : List (List (GapToken (Fin (14 + split.extraMarks)) split.gaps))',
    '  markedEdges : List (Sym2 (Fin (14 + split.extraMarks)))',
    '  auxiliaryMarks : List (Fin (14 + split.extraMarks) × Fin (14 + split.extraMarks))',
    '  leftMarks : List (Fin (14 + split.extraMarks))',
    '  rightMarks : List (Fin (14 + split.extraMarks))',
    '  baseMarks : List (Fin (14 + split.extraMarks + split.gaps))',
    '  baseSeparators : List (Fin (14 + split.extraMarks + split.gaps))',
    '',
    'abbrev DomainZeroModel.Mark (m : DomainZeroModel) := Fin (14 + m.split.extraMarks)',
    'abbrev DomainZeroModel.Gap (m : DomainZeroModel) := Fin m.split.gaps',
    'abbrev DomainZeroModel.Vertex (m : DomainZeroModel) (q : m.Gap → Nat) := GapVertex m.Mark q',
    'abbrev DomainZeroModel.baseSize (m : DomainZeroModel) := 14 + m.split.extraMarks + m.split.gaps',
    'def DomainZeroModel.sourceTokens (m : DomainZeroModel) := gapTourTokens m.sourceMarks',
    'def DomainZeroModel.targetTokens (m : DomainZeroModel) := gapTourTokens m.targetMarks',
    '',
    'def domainZeroModels : List DomainZeroModel := [',
    models.join(',\n'),
    ']',
    '',
    'def domainZeroCert : TwoStarDomainCert where',
    '  anchors := ' + cert.anchors,
    '  lengthFloor := ' + list(cert.lengthFloor),
    '  freeBlocks := ' + list(cert.freeBlocks),
    '  leftCenter := ' + cert.leftCenter,
    '  rightCenter := ' + cert.rightCenter,
    '  growth := ' + list(cert.growth, r => rules[r]),
    '  models := ' + list(cert.models, key),
    '  rows := [',
    cert.rows.map(row => '    ⟨' + row.mask + ',' + list(row.candidates, key) + '⟩').join(',\n'),
    '  ]',
    '',
    'end Kazazi',
    '',
    '#print axioms Kazazi.DomainZeroSplit',
    '#print axioms Kazazi.DomainZeroSplit.extraMarks',
    '#print axioms Kazazi.DomainZeroSplit.gaps',
    '#print axioms Kazazi.DomainZeroModel',
    '#print axioms Kazazi.DomainZeroModel.Mark',
    '#print axioms Kazazi.DomainZeroModel.Gap',
    '#print axioms Kazazi.DomainZeroModel.Vertex',
    '#print axioms Kazazi.DomainZeroModel.baseSize',
    '#print axioms Kazazi.DomainZeroModel.sourceTokens',
    '#print axioms Kazazi.DomainZeroModel.targetTokens',
    '#print axioms Kazazi.domainZeroModels',
    '#print axioms Kazazi.domainZeroCert',
    ''
  ];
  console.log(line.join('\n').trimEnd());
}
