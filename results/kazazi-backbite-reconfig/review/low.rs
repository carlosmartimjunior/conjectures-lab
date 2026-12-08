// Positive certificate discovery only. The census and verification use other implementations.
#![allow(dead_code)]
include!("../rust/src/ten_switch_census.rs");
fn cover(word: &[i8], lo: Vec<usize>, free: u16, rows: &mut Vec<Value>) {
    let sizes: Vec<_> = lo
        .iter()
        .enumerate()
        .map(|(i, x)| x + ((free >> i) & 1) as usize)
        .collect();
    let p = StarPair::new(word, &sizes);
    let pure = p
        .route(&p.p)
        .map(|r| json!({"route":r}))
        .or_else(|| p.bridge(&p.p).map(|b| json!({"bridge":b})));
    let result = if let Some(q) = pure {
        json!({"pure":q})
    } else if let Some(s) = find_two_star_cert(word, lo.clone(), free, &[]) {
        json!({"star":s})
    } else {
        let i = (0..lo.len())
            .filter(|&i| free >> i & 1 != 0 && lo[i] < 4)
            .min_by_key(|&i| lo[i]);
        if let Some(i) = i {
            cover(word, lo.clone(), free & !(1 << i), rows);
            let mut next = lo;
            next[i] += 1;
            cover(word, next, free, rows);
            return;
        }
        json!({"unresolved":true})
    };
    rows.push(json!({"word":word,"lo":lo,"free":free,"result":result}));
}
fn main() {
    let args: Vec<_> = std::env::args().collect();
    if args[1] == "compare-partitions" {
        // Observational comparison after the independent census has finished.
        // Every post-ordinal key must also fail the historical predicate.
        let mut output = BTreeMap::new();
        for entry in std::fs::read_dir(&args[2]).unwrap() {
            let file = entry.unwrap().path();
            if file.extension().and_then(|s| s.to_str()) != Some("txt") { continue; }
            let input = std::fs::read_to_string(file).unwrap();
            let mut lines = input.lines();
            let meta: Vec<usize> = lines.next().unwrap().split_whitespace().map(|s| s.parse().unwrap()).collect();
            let (k, mask) = (meta[0], meta[1]);
            let mut post = vec![];
            for key in lines {
                let c: Vec<u8> = key.bytes().map(|b| b - b'A').collect();
                let h: Vec<u8> = (0..c.len() as u8).collect();
                let hg = cycle_graph(&h,h.len());
                let cg = cycle_graph(&c,c.len());
                assert!(!physical_stage1_check_fast(&h,&c,&hg,&cg));
                if k < 9 || find_stage_c_shared(h.len(),k,&hg,&cg).is_none() {post.push(key.to_owned());}
            }
            output.insert(format!("{k}/{mask}"),post);
        }
        serde_json::to_writer(BufWriter::new(File::create(&args[3]).unwrap()),&output).unwrap();
        return;
    }
    let jobs: Vec<(Vec<i8>, u16)> = serde_json::from_reader(File::open(&args[1]).unwrap()).unwrap();
    let mut rows = vec![];
    for (word, mask) in jobs {
        let k = word.len();
        let free = ((1 << k) - 1) ^ mask;
        let sizes = (0..k)
            .map(|i| if mask >> i & 1 == 0 { 2 } else { 1 })
            .collect();
        cover(&word, sizes, free, &mut rows);
        println!("{word:?} domains so far {}", rows.len());
    }
    serde_json::to_writer(BufWriter::new(File::create(&args[2]).unwrap()), &rows).unwrap();
}
