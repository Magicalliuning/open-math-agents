// Enumerate rank 4 non-pairable basis pairs, with both common rays and common planes allowed.
// Label A=0123, B=4567. Bits index the 70 subsets of size four.
use std::collections::HashMap;
type M = u128;
fn bits(s: usize) -> impl Iterator<Item = usize> {
    let mut x = s;
    std::iter::from_fn(move || {
        if x == 0 {
            None
        } else {
            let b = x & x.wrapping_neg();
            x ^= b;
            Some(b)
        }
    })
}
fn ones(s: M) -> impl Iterator<Item = usize> {
    let mut x = s;
    std::iter::from_fn(move || {
        if x == 0 {
            None
        } else {
            let i = x.trailing_zeros();
            x &= x - 1;
            Some(i as usize)
        }
    })
}
fn sets(n: u32) -> Vec<usize> {
    (0usize..256).filter(|x| x.count_ones() == n).collect()
}
fn perms() -> Vec<[usize; 4]> {
    let mut p = vec![];
    for a in bits(15) {
        for b in bits(15 ^ a) {
            for c in bits(15 ^ a ^ b) {
                p.push([a, b, c, 15 ^ a ^ b ^ c]);
            }
        }
    }
    p
}
fn relabel(p: [usize; 4], q: [usize; 4], flip: bool) -> [usize; 256] {
    std::array::from_fn(|s| {
        bits(s)
            .map(|b| {
                let i = b.trailing_zeros() as usize;
                if i < 4 {
                    p[i] << (if flip { 4 } else { 0 })
                } else {
                    q[i - 4] << (if flip { 0 } else { 4 })
                }
            })
            .sum()
    })
}
struct Universe {
    ids: [M; 256],
    subsets: Vec<usize>,
    maps: Vec<[M; 70]>,
    cuts: Vec<M>,
    pl: Vec<[M; 3]>,
    side: M,
    across: M,
    gp: Vec<[u32; 3]>,
    codes: Vec<u32>,
}
fn universe() -> Universe {
    let mut ids = [0; 256];
    let subsets = sets(4);
    for (i, &s) in subsets.iter().enumerate() {
        ids[s] = 1u128 << i;
    }
    let mut rel = vec![];
    let mut cuts = vec![];
    for p in perms() {
        for q in perms() {
            for flip in [false, true] {
                rel.push(relabel(p, q, flip));
            }
        }
        let mut cut = 0;
        for a in 0usize..16 {
            let b = bits(a)
                .map(|x| p[x.trailing_zeros() as usize])
                .sum::<usize>();
            cut |= ids[(15 ^ a) | (b << 4)];
        }
        cuts.push(cut);
    }
    let maps = rel
        .iter()
        .map(|r| std::array::from_fn(|i| ids[r[subsets[i]]]))
        .collect();
    let mut pl = vec![];
    let mut gp = vec![];
    for s in sets(2) {
        for f in sets(4) {
            if s & f != 0 {
                continue;
            }
            let b: Vec<_> = bits(f).collect();
            let xy: Vec<_> = bits(s).collect();
            gp.push(std::array::from_fn(|i| {
                let w = [
                    xy[0],
                    xy[1],
                    b[0],
                    b[1 + i],
                    b[1 + (i + 1) % 3],
                    b[1 + (i + 2) % 3],
                ];
                w.iter()
                    .enumerate()
                    .map(|(j, x)| x.trailing_zeros() << (3 * j))
                    .sum::<u32>()
                    << 3
            }));
            pl.push(std::array::from_fn(|i| {
                let t = b[0] | b[i + 1];
                ids[s | t] | ids[s | (f ^ t)]
            }));
        }
    }
    let mut side = 0;
    let mut across = 0;
    for &s in &subsets {
        match (s & 15).count_ones() {
            1 | 3 => side |= ids[s],
            2 => across |= ids[s],
            _ => {}
        }
    }
    let codes = rel
        .iter()
        .map(|r| {
            let flip = (r[1] >= 16) as u32;
            (flip << 16)
                + (0..8)
                    .map(|j| (r[1 << j].trailing_zeros() % 4) << (2 * j))
                    .sum::<u32>()
        })
        .collect();
    Universe {
        ids,
        subsets,
        maps,
        cuts,
        pl,
        side,
        across,
        gp,
        codes,
    }
}
fn ren(m: M, r: &[M; 70]) -> M {
    ones(m).fold(0, |a, i| a | r[i])
}
fn minor_mask(t: usize, u: &Universe, opp: bool) -> M {
    bits(t)
        .map(|z| {
            let i = z.trailing_zeros();
            let s = (15 ^ (1 << (i % 4))) | (16 << (i / 4));
            u.ids[if opp { (s >> 4) | ((s & 15) << 4) } else { s }]
        })
        .sum()
}
struct Run {
    u: Universe,
    dot: Vec<(u32, [M; 4])>,
    order: Vec<usize>,
    targets: HashMap<M, u32>,
    stats: [usize; 8],
    defs: Vec<(usize, String)>,
}
fn pack(r: &mut Run, d: usize, token: String, seq: Vec<(bool, usize, u32)>) -> String {
    let mut out = String::new();
    for &(yes, i, c) in &seq {
        out += &format!(
            "(.{} {} {} ",
            if yes { "yes" } else { "no" },
            r.u.subsets[i],
            c
        );
    }
    out += &token;
    out += &")".repeat(seq.len());
    if out.len() > 4500 && d != 0 {
        let name = format!("part{}", r.defs.len());
        r.defs.push((d, format!("def {name} : Tree := {out}\n")));
        name
    } else {
        out
    }
}
fn visit(r: &mut Run, mut y: M, mut n: M, mut m: M, depth: usize) -> String {
    r.stats[0] += 1;
    let mut seq = vec![];
    macro_rules! end {
        ($k:expr,$t:expr) => {{
            r.stats[$k] += 1;
            return pack(r, depth, format!("(.leaf {})", $t), seq);
        }};
    }
    loop {
        let old = m;
        for (j, &cut) in r.u.cuts.iter().enumerate() {
            if cut & n != 0 {
                continue;
            }
            let token = 2 + ((r.u.codes[2 * j * 24] & 255) << 3);
            let b = cut & m;
            if b == 0 {
                end!(1, token)
            }
            if b.count_ones() == 1 {
                n |= b;
                m ^= b;
                seq.push((false, b.trailing_zeros() as usize, token));
                r.stats[5] += 1;
            }
        }
        for &(t, terms) in &r.dot {
            let mut num = 0;
            let mut rest = 0;
            for b in terms {
                if b & n == 0 {
                    num += 1;
                    rest |= b & m;
                }
            }
            if num == 0 {
                end!(2, t)
            }
            if num == 1 && rest != 0 {
                for i in ones(rest) {
                    seq.push((true, i, t));
                }
                y |= rest;
                m ^= rest;
                r.stats[6] += 1;
            }
        }
        for (j, &abc) in r.u.pl.iter().enumerate() {
            let mut poss = [0; 3];
            let mut k = 0;
            for i in 0..3 {
                if abc[i] & n == 0 {
                    poss[k] = i;
                    k += 1;
                }
            }
            if k == 1 {
                let s = abc[poss[0]] & m;
                let token = r.u.gp[j][poss[0]];
                if s == 0 {
                    end!(3, token)
                }
                if s.count_ones() == 1 {
                    n |= s;
                    m ^= s;
                    seq.push((false, s.trailing_zeros() as usize, token));
                    r.stats[7] += 1;
                }
            } else if k == 2 {
                let s = abc[poss[0]] & m;
                let t = abc[poss[1]] & m;
                if (s == 0 || t == 0) && s | t != 0 {
                    let token = r.u.gp[j][if s == 0 { poss[0] } else { poss[1] }];
                    for i in ones(s | t) {
                        seq.push((true, i, token));
                    }
                    m ^= s | t;
                    y |= s | t;
                    r.stats[7] += 1;
                }
            }
        }
        if old == m {
            break;
        }
    }
    for (j, a) in r.u.maps.iter().enumerate() {
        for &i in &r.order {
            let x = 1u128 << i;
            let z = a[i];
            if x == z {
                continue;
            }
            if m & (x | z) != 0 {
                break;
            }
            if y & x != 0 && n & z != 0 {
                end!(4, 3 + (r.u.codes[j] << 3))
            }
            if n & x != 0 && y & z != 0 {
                break;
            }
        }
    }
    if m == 0 {
        let a = r.targets[&y];
        return pack(r, depth, format!("(.leaf {a})"), seq);
    }
    let &i = r.order.iter().find(|&&i| m & (1 << i) != 0).unwrap();
    let b = 1u128 << i;
    let left = visit(r, y | b, n, m ^ b, depth + 1);
    let right = visit(r, y, n | b, m ^ b, depth + 1);
    pack(
        r,
        depth,
        format!("(.branch {} {left} {right})", r.u.subsets[i]),
        seq,
    )
}
fn quad(s: usize) -> String {
    format!(
        "⟨{}⟩",
        bits(s)
            .map(|b| b.trailing_zeros().to_string())
            .collect::<Vec<_>>()
            .join(",")
    )
}
fn main() {
    let u = universe();
    let mut order = vec![];
    let mut dot = vec![];
    let index = |flip, i: usize, j: usize| minor_mask(1 << (i + 4 * j), &u, flip);
    for flip in [false, true] {
        for i in 0..4 {
            for j in 0..4 {
                order.push(index(flip, i, j).trailing_zeros() as usize);
            }
            let a = std::array::from_fn(|k| index(flip, i, k) | index(!flip, k, i));
            dot.push((1 + (((flip as u32) * 4 + i as u32) << 3), a));
        }
    }
    order.extend(ones(u.across));
    let mut targets = HashMap::new();
    let mut inputs = std::fs::read_to_string("certificate.tsv")
        .unwrap()
        .lines()
        .skip(1)
        .map(|s| {
            let mut a = s.split_whitespace();
            let m = u128::from_str_radix(a.next().unwrap(), 16).unwrap();
            let pos = a.next().unwrap() != "0";
            (pos, m)
        })
        .collect::<Vec<_>>();
    inputs.sort_by_key(|x| x.0);
    for (j, &(_, m)) in inputs.iter().enumerate() {
        for (k, a) in u.maps.iter().enumerate() {
            targets.insert(ren(m, a), 4 + ((u.codes[k] + ((j as u32) << 17)) << 3));
        }
    }
    let y = u.ids[15] | u.ids[240];
    let m = u.side | u.across;
    println!("import Support\nimport Cycles\nimport OldData\nnamespace Ququart.Coverage\nopen Ququart.Algebra\nset_option maxRecDepth 16000\nset_option maxHeartbeats 64000000");
    println!(
        "def keys : List (Q 8) := [{}]",
        order
            .iter()
            .map(|&i| quad(u.subsets[i]))
            .collect::<Vec<_>>()
            .join(",")
    );
    println!("def full : List (Q 8) := [⟨0,1,2,3⟩,⟨4,5,6,7⟩] ++ keys");
    println!("def catalogue := (data.map Prod.fst) ++ oldCases.map Old.mask");
    let mut r = Run {
        u,
        order,
        dot,
        targets,
        stats: [0; 8],
        defs: vec![],
    };
    let body = visit(&mut r, y, 0, m, 0);
    for (_, d) in &r.defs {
        print!("{d}");
    }
    println!("def tree : Tree := {body}");
    println!(
        "{}",
        r#"
theorem full_spans : spansAll full := by
  unfold spansAll
  decide +kernel

theorem checked8 : verify (leaf8 full keys catalogue) tree initial8 = true := by
  decide +kernel

theorem covers8 (v : I → Ququart.Local.Vec) (hv : valid8 v) (hb : ¬ successful v) (hm : canonical v keys) :
    accounted catalogue v :=
  certify8 full_spans checked8 v hv hb hm

end Ququart.Coverage
#print axioms Ququart.Coverage.full_spans
#print axioms Ququart.Coverage.checked8
#print axioms Ququart.Coverage.covers8"#
    );
    eprintln!("stats {:?}, parts {}", r.stats, r.defs.len());
}
