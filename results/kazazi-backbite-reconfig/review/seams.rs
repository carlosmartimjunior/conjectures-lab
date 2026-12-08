// Independent census: physical degree slots, spanning path forest and inclusion-exclusion.
use std::{
    fs,
    io::{BufWriter, Write},
    path::Path,
    time::Instant,
};
type Adj = [u32; 20];
type Bits = [u64; 3];
fn edge(i: usize, j: usize) -> usize {
    let x = i.max(j);
    x * (x - 1) / 2 + i.min(j)
}
fn has(g: &Adj, i: usize, j: usize) -> bool {
    g[i] >> j & 1 != 0
}
fn toggle(g: &mut Adj, i: usize, j: usize) {
    g[i] ^= 1 << j;
    g[j] ^= 1 << i;
}
fn images(k: usize, m: usize) -> Vec<usize> {
    let mut out = vec![];
    for s in 0..k {
        for d in [1, k - 1] {
            let mut val = 0;
            for i in 0..k {
                val |= ((m >> i) & 1) << ((s + d * i) % k);
            }
            out.push(val);
        }
    }
    out.sort_unstable();
    out.dedup();
    out
}
fn universe(k: usize, n: usize, m: usize) -> i64 {
    if n < 3 {
        return 0;
    }
    let mut sum = 0;
    for s in 0usize..1 << k {
        let b = k - s.count_ones() as usize;
        let f = if b == 0 {
            1
        } else {
            let single = (0..k)
                .filter(|&i| m >> i & 1 != 0 && s >> i & 1 == 0 && s >> ((i + k - 1) % k) & 1 == 0)
                .count();
            (1..b as i64).product::<i64>() * (1i64 << (b - single)) / 2
        };
        sum += if s.count_ones() % 2 == 0 { f } else { -f };
    }
    sum
}
// For each possible first red-to-blue rotation, derive every sufficient
// second blue edge. Events are monotone in the partial blue edge set.
fn sufficient(n: usize, red: &Adj) -> (Vec<Bits>, Vec<(usize, usize)>) {
    let mut two = vec![[0; 3]; 190];
    let mut close = vec![];
    let new = |i: usize, j: usize| i != j && (i + 1) % n != j && (j + 1) % n != i;
    for i in 0..n {
        if !has(red, i, (i + 1) % n) {
            continue;
        }
        for d in [1, n - 1] {
            let s = if d == 1 { (i + 1) % n } else { i };
            let p: Vec<_> = (0..n).map(|t| (s + d * t) % n).collect();
            for j in 2..n {
                if !new(p[0], p[j]) || !has(red, p[j - 1], p[j]) {
                    continue;
                }
                let e = edge(p[0], p[j]);
                let mut q = p.clone();
                q[..j].reverse();
                if new(q[0], q[n - 1]) {
                    close.push((e, edge(q[0], q[n - 1])));
                }
                for _ in 0..2 {
                    for t in 2..n {
                        if new(q[0], q[t]) && has(red, q[t - 1], q[t]) {
                            let f = edge(q[0], q[t]);
                            two[e][f / 64] |= 1 << (f % 64);
                            two[f][e / 64] |= 1 << (e % 64);
                        }
                    }
                    q.reverse();
                }
            }
        }
    }
    (two, close)
}
struct Census {
    full: bool,
    n: usize,
    mask: usize,
    vertices: [usize; 20],
    red: Adj,
    common: Adj,
    bans: Vec<Bits>,
    close: Vec<(usize, usize)>,
    exam: u64,
    neither: u64,
    keys: Vec<String>,
}
impl Census {
    fn leaf(&mut self, b: &Adj) {
        self.exam += 1;
        let n = self.n;
        let mut walk = [0; 20];
        let (mut j, mut prev) = (0, 20);
        let mut seen = 0;
        for v in &mut walk[..n] {
            assert_eq!(seen >> j & 1, 0);
            seen |= 1 << j;
            *v = j;
            let next = ((b[j] | self.common[j]) & !(1 << prev)).trailing_zeros() as usize;
            prev = j;
            j = next;
        }
        assert_eq!(j, 0);
        if self.full {
            self.keys
                .push(walk[..n].iter().map(|i| (65 + *i as u8) as char).collect());
            return;
        }
        let mut end = false;
        for i in 0..n {
            if !has(b, walk[i], walk[(i + 1) % n]) {
                continue;
            }
            for d in [1, n - 1] {
                let s = if d == 1 { (i + 1) % n } else { i };
                let mut p = [0; 20];
                for t in 0..n {
                    p[t] = walk[(s + t * d) % n];
                }
                for j in 2..n {
                    if !has(&self.red, p[0], p[j]) || !has(b, p[j - 1], p[j]) {
                        continue;
                    }
                    p[..j].reverse();
                    end |= has(&self.red, p[0], p[n - 1]);
                    if self.mask != 0 && end {
                        return;
                    }
                    if (2..n).any(|t| has(&self.red, p[0], p[t]) && has(b, p[t - 1], p[t]))
                        || (0..n - 2)
                            .any(|t| has(&self.red, p[n - 1], p[t]) && has(b, p[t], p[t + 1]))
                    {
                        return;
                    }
                    p[..j].reverse();
                }
            }
        }
        self.neither += 1;
        if end {
            return;
        }
        if self.mask == 0 {
            let mut bits = [0u64; 3];
            for i in 0..n {
                let mut nb = b[i] & ((1 << i) - 1);
                while nb != 0 {
                    let j = nb.trailing_zeros() as usize;
                    nb &= nb - 1;
                    let e = edge(i, j);
                    bits[e / 64] |= 1 << (e % 64);
                }
            }
            if self.close.iter().any(|&(e, f)| {
                bits[e / 64] >> (e % 64) & 1 != 0 && bits[f / 64] >> (f % 64) & 1 != 0
            }) {
                return;
            }
        }
        self.keys
            .push(walk[..n].iter().map(|i| (65 + *i as u8) as char).collect());
    }
    fn visit(&mut self, free: u32, mate: &mut [usize; 20], b: &mut Adj, banned: Bits) {
        let a = free.trailing_zeros() as usize;
        let i = self.vertices[a];
        let rem = free ^ (1 << a);
        let mut js = rem;
        while js != 0 {
            let t = js.trailing_zeros() as usize;
            js &= js - 1;
            let j = self.vertices[t];
            if i == j || has(&self.red, i, j) || has(&self.common, i, j) || has(b, i, j) {
                continue;
            }
            if t % 2 == 1 && self.vertices[t - 1] == j && free >> (t - 1) & 1 != 0 {
                continue;
            }
            if b[i] != 0 && j < (b[i].trailing_zeros() as usize) {
                continue;
            }
            if (mate[a] == t) != (rem == 1 << t) {
                continue;
            }
            let e = edge(i, j);
            if banned[e / 64] >> (e % 64) & 1 != 0 {
                continue;
            }
            toggle(b, i, j);
            if rem == 1 << t {
                self.leaf(b);
            } else {
                let (l, r) = (mate[a], mate[t]);
                mate[l] = r;
                mate[r] = l;
                let f = self.bans[e];
                self.visit(
                    rem ^ (1 << t),
                    mate,
                    b,
                    [banned[0] | f[0], banned[1] | f[1], banned[2] | f[2]],
                );
                mate[l] = a;
                mate[r] = t;
            }
            toggle(b, i, j);
        }
    }
}
fn main() {
    let args: Vec<_> = std::env::args().collect();
    let dir = Path::new(&args[1]);
    fs::create_dir_all(dir).unwrap();
    let full = args.get(2).is_some_and(|s| s == "full-small");
    for k in 2..=if full { 7 } else { 10 } {
        for mask in 0..1 << k {
            let ms = images(k, mask);
            if !full && mask != ms[0] {
                continue;
            }
            let file = dir.join(format!("k{k}-m{mask}.txt"));
            if file.exists() {
                continue;
            }
            let start = Instant::now();
            let mut v = [0; 20];
            let mut n = 0;
            let (mut red, mut common) = ([0; 20], [0; 20]);
            for i in 0..k {
                v[2 * i] = n;
                if mask >> i & 1 == 0 {
                    toggle(&mut common, n, n + 1);
                    n += 1;
                }
                v[2 * i + 1] = n;
                n += 1;
            }
            for i in 0..k {
                toggle(&mut red, v[2 * i + 1], v[(2 * i + 2) % (2 * k)]);
            }
            let (mut bans, close) = sufficient(n, &red);
            if mask != 0 {
                for &(e, f) in &close {
                    bans[e][f / 64] |= 1 << (f % 64);
                    bans[f][e / 64] |= 1 << (e % 64);
                }
            }
            if full {
                bans.fill([0; 3]);
            }
            let total = universe(k, n, mask);
            let mut p = Census {
                full,
                n,
                mask,
                vertices: v,
                red,
                common,
                bans,
                close,
                exam: 0,
                neither: 0,
                keys: vec![],
            };
            if total > 0 {
                let mut mate = std::array::from_fn(|i| i ^ 1);
                p.visit((1 << (2 * k)) - 1, &mut mate, &mut [0; 20], [0; 3]);
            }
            p.keys.sort_unstable();
            if full {
                assert_eq!(p.keys.len() as i64, total);
            }
            let tmp = file.with_extension("part");
            let mut out = BufWriter::new(fs::File::create(&tmp).unwrap());
            writeln!(
                out,
                "{k} {mask} {} {total} {} {} {} {}",
                ms.len(),
                p.exam,
                p.neither,
                p.keys.len(),
                start.elapsed().as_millis()
            )
            .unwrap();
            for key in p.keys {
                writeln!(out, "{key}").unwrap();
            }
            out.flush().unwrap();
            drop(out);
            fs::rename(tmp, file).unwrap();
        }
        println!("k={k} complete");
    }
}
