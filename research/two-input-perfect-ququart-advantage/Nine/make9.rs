// Deterministic producer for the nine-label proof trees.
// All inferences on these witnesses are checked separately by Lean.
use std::collections::{BTreeMap, HashMap};
use std::fmt::Write;
type Mask = u128;
fn indices(x: usize) -> impl Iterator<Item = usize> {
    (0..9).filter(move |i| x & (1 << i) != 0)
}
fn bit(i: usize) -> usize {
    1 << i
}
fn permutations() -> Vec<[usize; 4]> {
    let mut out = vec![];
    for z in 0..256usize {
        let p = std::array::from_fn(|i| (z >> (2 * i)) & 3);
        if p.iter().map(|&i| bit(i)).fold(0, |a, b| a | b) == 15 {
            out.push(p)
        }
    }
    assert_eq!(out.len(), 24);
    out
}
struct Data {
    sets: Vec<usize>,
    masks: [Mask; 512],
    del: [Mask; 8],
    p: Vec<[usize; 4]>,
    good: Vec<Mask>,
}
impl Data {
    fn new() -> Self {
        let sets: Vec<_> = (0usize..512).filter(|s| s.count_ones() == 4).collect();
        assert_eq!(sets.len(), 126);
        let mut masks = [0; 512];
        for (i, &s) in sets.iter().enumerate() {
            masks[s] = 1u128 << i;
        }
        let del = std::array::from_fn(|i| {
            sets[..70]
                .iter()
                .filter(|&&s| s & bit(i) == 0)
                .map(|&s| masks[s])
                .sum()
        });
        let p = permutations();
        // Delete all but one member of every matched pair.
        let good = p
            .iter()
            .map(|v| {
                (0..16)
                    .map(|b| {
                        masks[(0..4)
                            .map(|i| {
                                if b & bit(i) == 0 {
                                    bit(i)
                                } else {
                                    bit(v[i] + 4)
                                }
                            })
                            .sum::<usize>()]
                    })
                    .sum()
            })
            .collect();
        Data {
            sets,
            masks,
            del,
            p,
            good,
        }
    }
}
struct Record {
    bases: Mask,
    round: usize,
    h: usize,
    g: usize,
}
fn input() -> Vec<Record> {
    let data = std::fs::read_to_string(std::env::args().nth(1).expect("certificate.tsv")).unwrap();
    data.lines()
        .skip(1)
        .map(|s| {
            let f: Vec<_> = s.split_whitespace().collect();
            Record {
                bases: u128::from_str_radix(f[0], 16).unwrap(),
                round: f[1].parse().unwrap(),
                h: usize::from_str_radix(f[2], 16).unwrap(),
                g: usize::from_str_radix(f[3], 16).unwrap(),
            }
        })
        .collect()
}
fn lift(d: &Data, m: Mask, i: usize) -> Mask {
    let mut v = 0;
    for &s in &d.sets[..70] {
        if s & bit(i) != 0 && d.masks[s] & m != 0 {
            v |= d.masks[(s ^ bit(i)) | 256];
        }
    }
    v
}
fn swap(d: &Data, m: Mask, i: usize) -> Mask {
    let mut v = m & d.del[i];
    for &s in &d.sets[..70] {
        if s & bit(i) != 0 && d.masks[(s ^ bit(i)) | 256] & m != 0 {
            v |= d.masks[s];
        }
    }
    v
}
fn ones(m: Mask) -> impl Iterator<Item = usize> {
    (0..126).filter(move |i| m & (1u128 << i) != 0)
}
fn encoding(perm: &[usize; 4]) -> usize {
    perm.iter().enumerate().map(|(i, x)| x << (2 * i)).sum()
}
type Dict = HashMap<Mask, (usize, usize, usize)>;
fn targets(d: &Data, cert: &[Record]) -> Dict {
    let mut out = HashMap::new();
    for p in &d.p {
        for q in &d.p {
            for off in [0, 4] {
                let t = encoding(p) + (encoding(q) << 8) + (off << 14);
                let r: Vec<_> = d.sets[..70]
                    .iter()
                    .map(|&s| {
                        d.masks[indices(s)
                            .map(|i| {
                                if i < 4 {
                                    bit(p[i] + off)
                                } else {
                                    bit(q[i - 4] + 4 - off)
                                }
                            })
                            .sum::<usize>()]
                    })
                    .collect();
                for (j, x) in cert.iter().enumerate() {
                    let m = ones(x.bases).map(|k| r[k]).sum();
                    if let Some((k, _, _)) = out.insert(m, (j, t, x.round)) {
                        assert_eq!(j, k)
                    }
                }
            }
        }
    }
    out
}
fn sparse(s: &str, d: &Data) -> Mask {
    let mut m = 0;
    for (i, ch) in s.chars().rev().enumerate() {
        let val = ch.to_digit(16).unwrap();
        for j in 0..4 {
            if val & (1 << j) != 0 {
                m |= d.masks[i * 4 + j];
            }
        }
    }
    m
}
fn read_table(name: &str, d: &Data) -> Vec<(Mask, String)> {
    std::fs::read_to_string(name)
        .unwrap()
        .lines()
        .filter_map(|s| {
            let (hex, tail) = s.trim_start().strip_prefix("⟨0x")?.split_once(", ")?;
            Some((sparse(hex, d), tail.to_string()))
        })
        .collect()
}
struct Tables {
    labels: Dict,
    bad: HashMap<Mask, usize>,
    more: HashMap<(Mask, bool, String), usize>,
    refs: Vec<(Mask, String)>,
}
fn tables(d: &Data, cert: &[Record]) -> Tables {
    let labels = targets(d, cert);
    let bad = read_table("ImpossibleData.lean", d)
        .into_iter()
        .enumerate()
        .map(|(i, (m, _))| (m, i))
        .collect();
    let more = read_table("ExtraData.lean", d)
        .into_iter()
        .enumerate()
        .map(|(i, (m, s))| {
            let (r, ss) = s.split_once("⟩, ").unwrap();
            ((m, ss.starts_with("true"), r.to_owned()), i)
        })
        .collect();
    let refs = read_table("OldData.lean", d)
        .into_iter()
        .map(|(m, s)| (m, s.split_once("⟩, ").unwrap().0.to_owned()))
        .collect();
    Tables {
        labels,
        bad,
        more,
        refs,
    }
}
// A GP witness is indexed by the surviving term.
struct Rule {
    mask: Mask,
    token: Vec<(Mask, usize)>,
}
impl Rule {
    fn witness(&self, one: Mask) -> usize {
        self.token.iter().find(|z| z.0 == one).unwrap().1
    }
}
fn rules(d: &Data, r: &Record) -> Vec<Rule> {
    let mut out = BTreeMap::new();
    for pair in (1usize..256).filter(|m| m.count_ones() == 2) {
        let mut it = indices(pair);
        let i = it.next().unwrap();
        let j = it.next().unwrap();
        for tri in (1usize..256).filter(|m| m.count_ones() == 3 && m & pair == 0) {
            let mut mask = 0;
            let mut token = vec![];
            for a in indices(tri) {
                let tail = tri ^ bit(a);
                if r.bases & d.masks[tail | pair] == 0 {
                    continue;
                }
                let mut it = indices(tail);
                let w = i
                    + (j << 4)
                    + (a << 8)
                    + (8 << 12)
                    + (it.next().unwrap() << 16)
                    + (it.next().unwrap() << 20);
                let m = d.masks[256 | pair | bit(a)];
                mask |= m;
                token.push((m, w << 3));
            }
            if mask != 0 {
                out.entry(mask).or_insert(Rule { mask, token });
            }
        }
    }
    out.into_values().collect()
}
#[derive(Default)]
struct Stats {
    nodes: usize,
    gp: usize,
    cut: usize,
    shortage: usize,
    down: usize,
    bad: usize,
    agree: usize,
}
struct Block<'a> {
    d: &'a Data,
    t: &'a Tables,
    r: &'a Record,
    side: usize,
    idx: usize,
    rules: &'a [Rule],
    cuts: Vec<(Mask, usize)>,
    pivots: Mask,
    stats: &'a mut Stats,
    parts: Vec<String>,
}
impl Block<'_> {
    fn pivot(&self, z: Mask) -> usize {
        (0..4)
            .find(|&j| z & self.d.masks[256 | ((15 ^ bit(j)) << self.side)] != 0)
            .unwrap_or(0)
    }
    fn end(&mut self, y: Mask) -> usize {
        let m = y | self.r.bases;
        for j in 0..4 {
            if y & self.d.masks[256 | ((15 ^ bit(j)) << self.side)] == 0 {
                continue;
            }
            if let Some(&(k, p, d)) = self.t.labels.get(&swap(self.d, m, j + self.side)) {
                if d < self.r.round {
                    self.stats.down += 1;
                    return 3 + (j << 3) + (p << 5) + (k << 22);
                }
            }
        }
        if let Some(&a) = self.t.bad.get(&m) {
            self.stats.bad += 1;
            return 4 + (a << 3);
        }
        let key = (m, self.side == 4, self.t.refs[self.idx].1.clone());
        let a = self.t.more[&key];
        self.stats.agree += 1;
        5 + (a << 3)
    }
    fn visit(&mut self, mut y: Mask, mut n: Mask) -> String {
        self.stats.nodes += 1;
        let mut seq = String::new();
        let mut forced = 0usize;
        macro_rules! force {
            ($op:expr,$m:expr,$w:expr) => {{
                let i = self.d.sets[$m.trailing_zeros() as usize];
                write!(seq, "(.{} {} {} ", $op, i, $w).unwrap();
                forced += 1;
            }};
        }
        macro_rules! leaf {
            ($t:expr) => {{
                write!(seq, "(.leaf {}){}", $t, ")".repeat(forced)).unwrap();
                return seq;
            }};
        }
        let mut split = 0u128;
        loop {
            let old = (y, n);
            let z = self.pivots & !n;
            if z.count_ones() < 2 {
                self.stats.shortage += 1;
                leaf!(1 + (self.pivot(z) << 3))
            }
            if z.count_ones() == 2 {
                for j in ones(z & !y) {
                    let b = 1u128 << j;
                    self.stats.shortage += 1;
                    force!("yes", b, 1 + (self.pivot(z ^ b) << 3));
                    y |= b;
                }
            }
            for &(c, t) in &self.cuts {
                if c & n != 0 {
                    continue;
                }
                let need = c & !y;
                if need == 0 {
                    self.stats.cut += 1;
                    leaf!(t)
                }
                if need.count_ones() == 1 {
                    self.stats.cut += 1;
                    force!("no", need, t);
                    n |= need;
                } else if split == 0 || need.count_ones() < split.count_ones() {
                    split = need;
                }
            }
            for r in self.rules {
                let a = r.mask & !n;
                if a.count_ones() == 1 {
                    self.stats.gp += 1;
                    let t = r.witness(a);
                    if a & y != 0 {
                        leaf!(t)
                    }
                    force!("no", a, t);
                    n |= a;
                }
                if a.count_ones() == 2 && a & y != 0 && a & !y != 0 {
                    self.stats.gp += 1;
                    let t = r.witness(a & y);
                    force!("yes", (a & !y), t);
                    y |= a;
                }
            }
            if (y, n) == old {
                break;
            }
        }
        let rest = ((1u128 << 126) - (1u128 << 70)) & !(y | n);
        if rest == 0 {
            let t = self.end(y);
            leaf!(t)
        }
        let i = if split & rest != 0 {
            split & rest
        } else {
            rest
        }
        .trailing_zeros() as usize;
        let left = self.visit(y | (1u128 << i), n);
        let right = self.visit(y, n | (1u128 << i));
        write!(
            seq,
            "(.branch {} {left} {right}){}",
            self.d.sets[i],
            ")".repeat(forced)
        )
        .unwrap();
        if seq.len() > 4600 {
            let name = format!("part{}", self.parts.len());
            self.parts.push(format!("def {name} : Tree := {seq}\n"));
            name
        } else {
            seq
        }
    }
}
fn main() {
    let d = Data::new();
    let mut cert = input();
    cert.sort_by_key(|r| r.round > 0);
    let t = tables(&d, &cert);
    let mut stats = Stats::default();
    let mut out = String::new();
    let mut sizes = vec![];
    let mut rownames = vec![];
    for (idx, r) in cert.iter().filter(|x| x.round > 0).enumerate() {
        assert_eq!(r.bases, t.refs[idx].0);
        let rules = rules(&d, r);
        let mut row = format!("namespace R{idx}\n");
        for side in [0, 4] {
            let mut cuts = BTreeMap::new();
            let group = 15 << side;
            let mut pivots = 0;
            for i in side..side + 4 {
                pivots |= d.masks[256 | (group ^ bit(i))];
                for (j, p) in d.good.iter().enumerate() {
                    if p & d.del[i] & !r.bases == 0 {
                        cuts.insert(
                            lift(&d, *p, i),
                            2 + ((i - side) << 3) + (encoding(&d.p[j]) << 5),
                        );
                    }
                }
            }
            let mut b = Block {
                d: &d,
                t: &t,
                r,
                side,
                idx,
                rules: &rules,
                cuts: cuts.into_iter().collect(),
                pivots,
                stats: &mut stats,
                parts: vec![],
            };
            let body = b.visit(d.masks[256 + r.h] | d.masks[256 + r.g], 0);
            writeln!(row, "namespace S{side}").unwrap();
            for part in b.parts {
                row += &part;
            }
            writeln!(row, "def root : Tree := {body}\nend S{side}").unwrap();
        }
        writeln!(row,"theorem ok : checkAt {idx} S0.root S4.root = true := by decide +kernel\ntheorem result : batch {idx} {} := oneBatch _ _ _ ok\nend R{idx}",idx+1).unwrap();
        sizes.push((row.len(), idx));

        out += &row;
        rownames.push(format!("R{idx}.result"));
    }
    sizes.sort_unstable();
    println!("largest row (bytes, index) {:?}", sizes.last().unwrap());
    println!(
        "bytes {} nodes {} gp {} cuts {} shortage {} lower {} impossible {} agree {}",
        out.len(),
        stats.nodes,
        stats.gp,
        stats.cut,
        stats.shortage,
        stats.down,
        stats.bad,
        stats.agree
    );
    std::fs::write("Checked9.lean",format!("{HDR}{out}\ntheorem all9checked : ∀ z ∈ ranked, works z := allBatch {}\nend Ququart.Coverage\n#print axioms Ququart.Coverage.all9checked\n",join(&rownames))).unwrap();
}
const HDR:&str="import Verify9\nnamespace Ququart.Coverage\nset_option maxRecDepth 20000\nset_option maxHeartbeats 64000000\n";
fn join(v: &[String]) -> String {
    if v.len() == 1 {
        return v[0].clone();
    }
    let m = v.len() / 2;
    format!("(joinBatch {} {})", join(&v[..m]), join(&v[m..]))
}
