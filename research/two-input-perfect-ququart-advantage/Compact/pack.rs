// Deterministic producer for the nine-label proof trees.
// All inferences on these witnesses are checked separately by Lean.
use std::collections::{BTreeMap, HashMap};
use std::fmt::Write;
const DIG: &[u8] = b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789-_";
fn enc(mut x: Mask, n: usize) -> String {
    let mut s = String::new();
    for _ in 0..n {
        s.push(DIG[(x % 64) as usize] as char);
        x >>= 6;
    }
    assert_eq!(x, 0);
    s
}
fn code(mut x: usize) -> String {
    let mut s = String::new();
    while x >= 32 {
        s += &enc(32 + (x % 32) as Mask, 1);
        x >>= 5;
    }
    s + &enc(x as Mask, 1)
}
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
        macro_rules! force {
            ($op:expr,$m:expr,$w:expr) => {{
                let t = $w;
                if t % 8 != 0 {
                    seq += &enc(if $op == "yes" { 2 } else { 3 }, 1);
                    seq += &enc(($m.trailing_zeros() - 70) as Mask, 1);
                    seq += &code(t);
                }
            }};
        }
        macro_rules! leaf {
            ($t:expr) => {{
                let w = $t;
                if w % 8 != 0 {
                    seq.push('B');
                    seq += &code(w);
                }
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
            let mut gp = false;
            for r in self.rules {
                let a = r.mask & !n;
                if a.count_ones() == 1 {
                    self.stats.gp += 1;
                    if !gp {
                        seq.push('A');
                        gp = true;
                    }
                    let t = r.witness(a);
                    if a & y != 0 {
                        leaf!(t)
                    }
                    force!("no", a, t);
                    n |= a;
                }
                if a.count_ones() == 2 && a & y != 0 && a & !y != 0 {
                    self.stats.gp += 1;
                    if !gp {
                        seq.push('A');
                        gp = true;
                    }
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
        seq + &enc((i - 70 + 4) as Mask, 1) + &left + &right
    }
}
fn main() {
    let d = Data::new();
    let mut cert = input();
    cert.sort_by_key(|r| r.round > 0);
    let t = tables(&d, &cert);
    let mut stats = Stats::default();
    let mut out = String::new();

    let mut rownames = vec![];
    for (idx, r) in cert.iter().filter(|x| x.round > 0).enumerate() {
        assert_eq!(r.bases, t.refs[idx].0);
        let rules = rules(&d, r);
        let mut row = format!("theorem r{idx} : batch {idx} {} := oneBatch {idx}", idx + 1);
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
            };
            let body = b.visit(d.masks[256 + r.h] | d.masks[256 + r.g], 0);
            let head = enc(r.bases, 12)
                + &enc((d.masks[256 + r.h].trailing_zeros() - 70) as Mask, 1)
                + &enc((d.masks[256 + r.g].trailing_zeros() - 70) as Mask, 1);
            write!(row, " (nTree \"{head}{body}\")").unwrap();
        }
        writeln!(row, " (by decide +kernel)").unwrap();
        out += &row;
        rownames.push(format!("r{idx}"));
    }
    println!(
        "9 bytes {} nodes {} gp {} cuts {} shortage {} lower {} impossible {} agree {}",
        out.len(),
        stats.nodes,
        stats.gp,
        stats.cut,
        stats.shortage,
        stats.down,
        stats.bad,
        stats.agree
    );
    let nine=format!("namespace Ququart.Coverage\nset_option maxRecDepth 20000\nset_option maxHeartbeats 64000000\n{out}\ntheorem all9checked : ∀ z ∈ ranked, works z := allBatch {}\nend Ququart.Coverage\n#print axioms Ququart.Coverage.all9checked\n",join(&rownames));
    assemble(&d, &nine);
}
fn join(v: &[String]) -> String {
    if v.len() == 1 {
        return v[0].clone();
    }
    let m = v.len() / 2;
    format!("(joinBatch {} {})", join(&v[..m]), join(&v[m..]))
}
fn steps(s: &str) -> String {
    let mut z = String::new();
    for item in s.split('⟨').skip(1) {
        let digits = item.split('⟩').next().unwrap();
        let mut t = 0;
        for (j, x) in digits.split(',').enumerate() {
            t |= x.parse::<Mask>().unwrap() << (4 * j);
        }
        z += &enc(t, 4);
    }
    enc((z.len() / 4) as Mask, 1) + &z
}
fn algebra(d: &Data, name: &str, kind: usize) -> String {
    let src = read(name);
    let mut out = String::new();
    let mut buf = String::new();
    let mut active = false;
    for line in src.lines() {
        if !active && line.starts_with("def ") && line.ends_with(" := [") {
            active = true;
            out += line.strip_suffix('[').unwrap();
        } else if active && line.trim() == "]" {
            writeln!(out, "records {kind} \"{buf}\"").unwrap();
            buf.clear();
            active = false;
        } else if active {
            let Some((h, rest)) = line.split_once("0x") else {
                continue;
            };
            assert!(h.trim() == "(" || h.trim() == "⟨");
            let (hex, mut tail) = rest.split_once(", ").unwrap();
            buf += &enc(sparse(hex, d), if kind < 2 { 12 } else { 21 });
            if kind == 1 || kind == 3 {
                let (r, t) = tail.split_once("⟩, ").unwrap();
                tail = t;
                let mut m = 0;
                for (i, x) in r[3..].split(',').enumerate() {
                    m |= x.parse::<Mask>().unwrap() << (3 * i);
                }
                if kind == 3 && tail.starts_with("true") {
                    m += 1 << 21
                }
                buf += &enc(m, 4);
            }
            if kind == 1 {
                buf += &enc(tail.matches('(').count() as Mask, 1);
                for trace in tail.split('(').skip(1) {
                    let (i, l) = trace.split_once(", ").unwrap();
                    buf += &enc(i.parse().unwrap(), 1);
                    buf += &steps(l);
                }
            } else {
                buf += &steps(tail);
            }
        } else {
            writeln!(out, "{line}").unwrap();
        }
    }
    assert!(!active);
    out
}
fn read(name: &str) -> String {
    std::fs::read_to_string(format!("{name}.lean"))
        .unwrap()
        .lines()
        .filter(|l| {
            !l.starts_with("import ")
                && !l.starts_with("#print axioms")
                && !l.trim_start().starts_with("--")
        })
        .map(|s| s.to_string() + "\n")
        .collect()
}
fn eight() -> String {
    let mut out = String::new();
    let mut parts: HashMap<String, String> = HashMap::new();
    for l in read("Eight").lines() {
        if let Some((name, expr)) = l.split_once(" : Tree := ") {
            let mut v = expr
                .split(|c: char| c == '(' || c == ')' || c == ' ')
                .filter(|s| !s.is_empty());
            let mut body = String::new();
            while let Some(op) = v.next() {
                if op.starts_with("part") {
                    body += &parts[op];
                    continue;
                }
                if op == ".leaf" {
                    let t = v.next().unwrap().parse::<usize>().unwrap();
                    body += &code(t * 4);
                } else {
                    let index = v.next().unwrap().parse::<usize>().unwrap();
                    let k = if op == ".branch" {
                        1
                    } else if op == ".yes" {
                        2
                    } else {
                        assert_eq!(op, ".no");
                        3
                    };
                    let t = if k == 1 {
                        0
                    } else {
                        v.next().unwrap().parse::<usize>().unwrap()
                    };
                    body += &code((t << 10) + (index << 2) + k);
                }
            }
            parts.insert(name[4..].to_owned(), body.clone());
            if name == "def tree" {
                writeln!(out, "def tree : Tree := eTree \"{body}\"").unwrap();
            }
        } else {
            writeln!(out, "{l}").unwrap();
        }
    }
    out
}
fn assemble(d: &Data, nine: &str) {
    let imports="import Mathlib.Analysis.Matrix.Order\nimport Mathlib.Tactic.Ring\nimport Mathlib.Tactic.FinCases\nimport Mathlib.Tactic.LinearCombination\nimport Lean\n\n/-!\nFour messages for two-setting perfect ququart games.\nSelf-contained research proof by Magicalliuning with OpenAI Codex (GPT-6 family).\nFor https://lefttosolve.com/physics/p/two-input-perfect-ququart-advantage\n\nCheck with Lean 4.33.1 and matching Mathlib, using lean -j2 -DElab.async=false.\nMain result Ququart.no_advantage. Also see Ququart.universal_pairing and\nQuquart.uniform_decoder. This file contains its own data and proof terms.\nThe Packing namespace only expands data into literals and Tree constructors.\nEvery tree is verified by decide +kernel. No external computation is trusted.\nSee the companion note for a proof outline and data format.\n-/\n";
    let mut out = imports.to_owned();
    for name in [
        "Bridge",
        "Local",
        "Identities",
        "Signed",
        "Support",
        "Relabel",
        "Unpack",
        "Cycles",
        "OldData",
        "Eight",
        "Catalogue",
        "ExtraData",
        "ImpossibleData",
        "Extension",
        "Verify9",
        "Descent",
        "Game",
        "Checked9",
        "Final",
    ] {
        let src = match name {
            "Eight" => eight(),
            "Checked9" => nine.to_owned(),
            "Cycles" => algebra(d, name, 0),
            "OldData" => algebra(d, name, 1),
            "ImpossibleData" => algebra(d, name, 2),
            "ExtraData" => algebra(d, name, 3),
            _ => read(name),
        };
        println!("{name} {}", src.len());
        out += &format!("\n/- {name} -/\n");

        out += &src.replace("The finite certificate is external.", "The finite certificate follows below.");
    }
    out+="\n#print axioms Ququart.no_advantage\n#print axioms Ququart.universal_pairing\n#print axioms Ququart.uniform_decoder\n";
    println!("total {} bytes", out.len());
    std::fs::write("Ququart.lean", out).unwrap();
}
