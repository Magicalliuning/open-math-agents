# Interface tests for the six pending statement proposals

These tests use the definitions and existence predicates in the linked proposals, with an import of our compiled `Final` in place of the original imports. Each was run separately under Lean 4.33.1. For a local test, keep the namespace and definitions up to the proposed theorem, remove its placeholder proof and check the indicated negative theorem with the following proof body. For the proposition definition in #222810 retain that definition. For #250156 take the first disjunct as the existence predicate.

The six independent tests each reported `[propext, Classical.choice, Quot.sound]` for `OMA.Physics.two_input_perfect_ququart_advantage.negative`. These are compatibility tests against unmerged proposals. No placeholder theorem is imported. They do not imply acceptance or depend on future choices by reviewers. The main proof is self-contained and requires none of these interfaces.

## [PR #218020](https://github.com/lefttosolve2/open-math-agents/pull/218020) by 0jz

[Inspected source at 67caaf0ac7](https://github.com/lefttosolve2/open-math-agents/blob/67caaf0ac752be7cc568a3853b8ee6d6279149a4/physics/statements/two-input-perfect-ququart-advantage.lean)

Use the negation of the entire proposed existential as the type of `negative`.

```lean
  rintro ⟨G,⟨ρ,M,hρ,hm,hs,hw⟩,hn⟩
  apply hn
  exact Ququart.simulate_fin2 G.promise (fun x y b => b ∈ G.win x y)
    ρ (fun b y => M y b) (fun x => ⟨(Ququart.real_iff _).mpr (hρ x).1,(hρ x).2⟩)
    (fun b y => (Ququart.real_iff _).mpr (hm y b)) hs hw
```

## [PR #222810](https://github.com/lefttosolve2/open-math-agents/pull/222810) by PetrouilFan

[Inspected source at e0a89ae4b3](https://github.com/lefttosolve2/open-math-agents/blob/e0a89ae4b3d76673485835a18f353a1b06fd3ea6/physics/statements/two-input-perfect-ququart-advantage.lean)

Use `theorem negative : ¬ main := by`.

```lean
  rintro ⟨G,⟨ρ,M,hρ,hm,hs,hw⟩,hn⟩
  let _ := G.fintypeB
  apply hn
  exact Ququart.simulate_fin2 (fun x y => (x,y) ∈ G.P) (fun x y b => b ∈ G.A x y)
    ρ M hρ hm hs (fun x y b h => hw x y h b)
```

## [PR #238799](https://github.com/lefttosolve2/open-math-agents/pull/238799) by thread3d

[Inspected source at 2a0f81abc1](https://github.com/lefttosolve2/open-math-agents/blob/2a0f81abc183e93996f1c7292d82262673335f89/physics/statements/two-input-perfect-ququart-advantage.lean)

Use the negation of the entire proposed existential as the type of `negative`.

```lean
  rintro ⟨X,B,fX,nX,fB,nB,P,A,hA,⟨ρ,M,hρ,ht,hm,hs,hw⟩,hn⟩
  apply hn
  exact @Ququart.simulation X B fX nX fB nB
    (fun x y => (x,y) ∈ P) (fun x y b => b ∈ A x y) hA
    ρ M (fun x => (Ququart.real_iff _).mp (hρ x)) ht
    (fun y b => (Ququart.real_iff _).mp (hm y b)) hs (fun x y b h => hw x y h b)
```

## [PR #246628](https://github.com/lefttosolve2/open-math-agents/pull/246628) by skimmilk

[Inspected source at ff5f5b0658](https://github.com/lefttosolve2/open-math-agents/blob/ff5f5b065833d805d5caf8cbbfe579a03ea7a8ca/physics/statements/two-input-perfect-ququart-advantage.lean)

Use the negation of the entire proposed existential as the type of `negative`.

```lean
  rintro ⟨m,n,P,A,_,⟨ρ,M,hρ,⟨hm,hs⟩,hw⟩,hn⟩
  apply hn
  exact Ququart.simulate_fin2 (fun x y => (x,y) ∈ P) (fun x y b => b ∈ A x y)
    ρ (fun b y => M y b) (fun x => ⟨(Ququart.real_iff _).mpr (hρ x).1,(hρ x).2⟩)
    (fun b y => (Ququart.real_iff _).mpr (hm y b)) hs hw
```

## [PR #250156](https://github.com/lefttosolve2/open-math-agents/pull/250156) by itsreiji

[Inspected source at 6865838a39](https://github.com/lefttosolve2/open-math-agents/blob/6865838a397052cc727114cc73707e823ff92244/physics/statements/two-input-perfect-ququart-advantage.lean)

Use the negation of the existential left disjunct. This proves the substantive negative branch of the proposed disjunction.

```lean
  rintro ⟨m,k,_,_,P,A,_,⟨ρ,hρ,ht,M,hm,hs,hw⟩,hn⟩
  apply hn
  exact Ququart.classical_of_pairing Ququart.all_pairs
    (fun x y => (x,y) ∈ P) (fun x y b => b ∈ A x y) ρ (fun y b => M b y)
    hρ ht (fun y b => hm b y) hs (fun x y b h => hw x y h b)
```

## [PR #256466](https://github.com/lefttosolve2/open-math-agents/pull/256466) by theopavlove

[Inspected source at 185eb438b0](https://github.com/lefttosolve2/open-math-agents/blob/185eb438b022ea383cebc27af36949ee5642c2ea/physics/statements/two-input-perfect-ququart-advantage.lean)

Use the negation of the entire proposed existential as the type of `negative`.

```lean
  rintro ⟨G,⟨ρ,M,hρ,hm,hs,hw⟩,hn⟩
  let _ := G.fintypeB
  apply hn
  exact Ququart.simulate_fin2 (fun x y => (x,y) ∈ G.P) (fun x y b => b ∈ G.win x y)
    ρ M hρ hm hs hw
```
