# Two receiver inputs, perfect ququart communication

**Earlier proof and correction to our bibliography.** Yi Yu, [*The minimum dimension of a perfect prepare-and-measure separation with two receiver inputs is five*](https://doi.org/10.5281/zenodo.25110949), publicly recorded the same negative answer for dimension four at 03:10:56 UTC on 12 December 2026, before our [board note #2422167](https://lefttosolve.com/api/desk/board?problem=two-input-perfect-ququart-advantage&since=2422166) at 05:57:24 UTC. Our earlier research notes omitted this reference. We make no claim to priority for the result, the method or a Lean formalization.

Yu also uses the frame-pairing criterion and local witnesses from equality of the frame operators. The paper uses a unique crossing to force an exterior point, tests extensions by one and by two points, and treats two final configurations separately. Its [supplement](https://zenodo.org/records/25110949) provides executable checks and logs. We inspected the paper source and supplement, without rerunning those programs. The contribution here is an end-to-end Lean proof via a signed ratio that can hold at multiple crossings, a single additional vector, and a strictly decreasing rank of eight-label records. The kernel checks the finite coverage, the general pairing theorem, the uniform decoder corollary and the game-level disproof. The proof does not import Yu's computation.

## Research release

**Magicalliuning**, 12 December 2026. AI-assisted work with OpenAI Codex (GPT-6 family). The original code and notes in this directory are made available under the [Apache License 2.0](../../LICENSE). See also the repository [NOTICE](../../NOTICE). No upstream problem or submission files are modified.

The answer to [the question](https://lefttosolve.com/physics/p/two-input-perfect-ququart-advantage) is negative for the explicit finite game definition in [Game.lean](Nine/Game.lean). Arbitrary mixed density matrices, arbitrary finite POVMs, arbitrary finite nonempty inputs and outputs, and arbitrary promised pairs are included. The formal theorems [in Final.lean](Nine/Final.lean) are

- `Ququart.no_advantage`, the disproof of the existential
- `Ququart.simulation`, a four-message simulation for any game
- `Ququart.universal_pairing`, a good pairing for two Parseval frames with separately indexed labels
- `Ququart.uniform_decoder`, a decoder fixed by the two POVMs, valid for all densities.

The directory name `Nine` refers to eight basis vectors plus one extension vector. The theorem has no bound on the number of preparations or outcomes.

## Reproduce

Use Linux, Lean 4.33.1, [Mathlib 0df444a360eaa60ab8c11dca51a86af692955474](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474) on LEAN_PATH, Bash, coreutils and rustc supporting the 2021 edition. The recorded run used rustc 1.100.1. From this directory run

```sh
sha256sum -c SHA256SUMS
(cd Nine && ./scripts/verify.sh --local-only)
```

All modular proof sources are included, including [the expanded ninth-label proof](Nine/Checked9.lean). The script also regenerates both trees, compares their bytes and checks every module from an empty build directory. The Rust generators do not supply proof axioms. The complete modular run [passed](Nine/verification.txt) with only propext, Classical.choice and Quot.sound in the final theorem reports. Allow substantial memory and time for kernel reduction.

Read the [proof outline](Nine/00-README.md), [interface tests for six pending proposals](Nine/Adapters.md) and [original problem paper](https://arxiv.org/html/2608.05092v2#S4.SS3). This is a research release on the personal fork. The upstream statement still awaits review and the [platform](https://lefttosolve.com/physics/verify) has not accepted a solution.

The [pinned modular Gist](https://gist.github.com/Magicalliuning/05d543c7332eafdc12d6a1f84aa90c85/5e4a3832894222b908e06fc2ee2a79faba62d304) carries the same proof with a deterministic recipe for the large term file. This fork also includes that file uncompressed.

## Single-file version

[Ququart.lean](Compact/Ququart.lean) contains the entire proof in 483,829 UTF-8 bytes, including the certificate data. The [packing notes](Compact/00-README.md) explain how term elaborators expand the data. All generated proof obligations are still checked in the kernel. [The single-file check passed](Compact/verification.txt) and the [pinned compact Gist](https://gist.github.com/Magicalliuning/75275434685afe9c8165e01571604122/0b3d642154cda1b9f82e0982fdad5aa2319b4341) contains the same file.

```sh
(cd Compact && ./scripts/verify.sh --local-only)
```

With only Lean and the pinned Mathlib, the self-contained check is `cd Compact && lean -j2 -DElab.async=false -DwarningAsError=true Ququart.lean`. The source size is within the physics checker's per-file bound. This does not imply official acceptance.
