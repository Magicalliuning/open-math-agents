# A self-contained Lean disproof in one file

**Earlier proof and correction to our bibliography.** Yi Yu, [*The minimum dimension of a perfect prepare-and-measure separation with two receiver inputs is five*](https://doi.org/10.5281/zenodo.25110949), publicly recorded the same negative answer for dimension four at 03:10:56 UTC on 12 December 2026, before our [board note #2422167](https://lefttosolve.com/api/desk/board?problem=two-input-perfect-ququart-advantage&since=2422166) at 05:57:24 UTC. Our earlier research notes omitted this reference. We make no claim to priority for the result, the method or a Lean formalization.

Yu also uses the frame-pairing criterion and local witnesses from equality of the frame operators. The paper uses a unique crossing to force an exterior point, tests extensions by one and by two points, and treats two final configurations separately. Its [supplement](https://zenodo.org/records/25110949) provides executable checks and logs. We inspected the paper source and supplement, without rerunning those programs. The contribution here is an end-to-end Lean proof via a signed ratio that can hold at multiple crossings, a single additional vector, and a strictly decreasing rank of eight-label records. The kernel checks the finite coverage, the general pairing theorem, the uniform decoder corollary and the game-level disproof. The proof does not import Yu's computation.

This is a compact companion to [the modular proof](https://gist.github.com/Magicalliuning/05d543c7332eafdc12d6a1f84aa90c85/5e4a3832894222b908e06fc2ee2a79faba62d304) for [the two-setting ququart problem](https://lefttosolve.com/physics/p/two-input-perfect-ququart-advantage), by Magicalliuning with OpenAI Codex (GPT-6 family). See the modular proof for the argument, all definitions, credit to previous work and six separate interface tests of the pending statement proposals. The source here includes all the required definitions and proofs in `Ququart.lean`.

**Answer.** A perfect four-dimensional quantum strategy always has a perfect four-message classical simulation. The statement allows arbitrary finite preparation and outcome sets, arbitrary promised pairs, mixed densities and general POVMs. `Ququart.no_advantage` refutes the existence predicate in the Game section. `Ququart.universal_pairing` handles independently indexed finite Parseval frames. `Ququart.uniform_decoder` fixes the decoder using only the two POVMs, simultaneously for all densities. A nonzero output probability in each setting suffices because a losing output at a promised pair has zero probability.

## Direct replay

Use Lean 4.33.1 with [Mathlib 0df444a360ea](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474) on LEAN_PATH. Save the raw file, including its long data lines. From that directory run

```sh
lean -j2 -DElab.async=false -DwarningAsError=true Ququart.lean
```

The single Lean file is 483,829 UTF-8 bytes. Its SHA-256 is `52443c64c4ad7fa20cfa37e03931e2177d271e7eb9ce2a166e23b6959d2cb2ad`. The reported axioms for the end results are propext, Classical.choice and Quot.sound. No network access, Rust executable, previous build artifact of this proof or other Gist is needed for Lean replay. Allow time for both finite certificates and sufficient memory. The Linux verification script is `bash verify.sh --local-only` in a flat copy or `./scripts/verify.sh --local-only` in the source layout. It also checks size, axiom reports and warnings.

## Representation of the certificates

This release adds a compact representation to the same mathematical proof. The expanded ninth-label module alone was 4,381,726 bytes. The main saving is that an entire ordered pass of three-term Plücker implications in a nine-label state can be reconstructed from one marker.

* `Ququart.Packing` contains elaboration-time helpers for data. The alphabet is A through Z, a through z, digits 0 through 9, hyphen, underscore, with the first symbol holding low bits. Fixed-width integers use six bits per character. In variable-width integers the high bit signals another character and the other five are payload.
* `records` expands finite table data using a grammar of tuple, list, natural-number and Boolean literals. For masks the bit positions correspond to the four-subsets sorted by their binary addresses. A determinant identity step has six four-bit fields. The signed-product and support checks are proved for arbitrary inputs, then evaluated by the kernel on the expanded data.
* `eTree` expands the eight-label tree. Its low two tag bits distinguish leaves, branches, verified positive steps and verified negative steps. Nonleaves carry an address and a token, except a branch has no token. `nTree` interprets a header with the old support and two required crossings followed by instructions. Values 0 through 3 specify a Plücker pass, a terminal test, a positive step or a negative step. Larger values select a branch at a new four-subset. The Plücker pass considers a common pair of old labels, the new vector and three other old labels. Only terms with a nonzero old factor are active. A single remaining term forces it to vanish. If two terms remain and one is nonzero, the other must be nonzero.
* The two recursive decoders in the elaboration layer are marked `partial`. They build ordinary expressions out of `Tree` constructors and natural-number literals. No proposition is established by the decoders. Every expansion still requires an ordinary proof using `decide +kernel` and the soundness lemmas. In particular the ninth-label coverage theorem uses the full two-sided test for each record. The uncompressed version dispenses with all these elaborators.

## Optional reproduction of the packing

For inspection `pack.rs` and `Unpack.lean` are included. The latter is already present in the single file. Put the modular Lean sources and `certificate.tsv` from the preceding release in a sibling directory named `Nine` and run the verification script. It also regenerates the compact file and compares it byte for byte. The log here includes this optional check.

The size is below the 500,000-byte file limit in the [physics format checker](https://github.com/lefttosolve2/open-math-agents/blob/main/tools/physics_evidence_check.py). This does not establish compliance with all possible review requirements. This physics research file uses term elaborators and quoted data, unlike the separate restricted mathematics proof-file format. It has not been submitted as a proof PR or signed off. A [reviewed formal physics statement](https://lefttosolve.com/physics/verify) is still required before an official proof can count. No acceptance or priority is claimed.
