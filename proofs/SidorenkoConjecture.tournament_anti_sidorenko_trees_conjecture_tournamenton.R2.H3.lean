import OMAReductions.R_SidorenkoConjecture_tournament_anti_sidorenko_trees_conjecture_tournamenton_R2
import Mathlib.Combinatorics.SimpleGraph.Operations
import Mathlib.Combinatorics.SimpleGraph.Sum
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Kernel.Representation
import Mathlib.Tactic
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.GroupTheory.Perm.Cycle.Type

/-! The symmetric-tree induction step for tournamenton densities.

The common-root gluing specializes isomorphic pair pruning of He, Mani, Nie,
Tung and Wei, Theorem 1.3 of arXiv:2512.11222. We also treat an automorphism
interchanging the two ends of an edge. The relabelling lemma in R2 comes from
@marcusbuffett's R1 reduction. -/

open MeasureTheory LimitObjects

namespace TournamentonBranchPairing

private lemma weighted_integrable {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hf : Integrable f μ) {k : α → UnitInterval} (hk : Measurable k) :
    Integrable (fun y => (k y : ℝ) * f y) μ := by
  apply hf.bdd_mul (c := 1) (measurable_subtype_coe.comp hk).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun y => by
    change ‖(k y : ℝ)‖ ≤ 1
    simpa only [Real.norm_eq_abs, abs_of_nonneg (k y).property.1] using (k y).property.2

section Gluing

open scoped Classical

variable {A B : Type*} [Fintype A] [Fintype B]

/-- Keep both digraphs and add the single arc from the left root to the right root. -/
def joinAt (D : Digraph A) (G : Digraph B) (a : A) (b : B) : Digraph (A ⊕ B) where
  Adj
    | .inl i, .inl j => D.Adj i j
    | .inr i, .inr j => G.Adj i j
    | .inl i, .inr j => i = a ∧ j = b
    | .inr _, .inl _ => False

theorem measurable_integrand (D : Digraph A) [DecidableRel D.Adj] (W : Tournamenton) :
    Measurable (tournamentonHomIntegrand D W) := by
  apply Finset.measurable_prod
  intro i _
  exact measurable_subtype_coe.comp
    (W.measurable.comp ((measurable_pi_apply i.1).prodMk (measurable_pi_apply i.2)))

theorem integrand_bounds (D : Digraph A) [DecidableRel D.Adj] (W : Tournamenton)
    (x : A → UnitInterval) : 0 ≤ tournamentonHomIntegrand D W x ∧
      tournamentonHomIntegrand D W x ≤ 1 := by
  constructor
  · exact Finset.prod_nonneg fun i _ => (W (x i.1,x i.2)).property.1
  · exact Finset.prod_le_one (fun i _ => (W (x i.1,x i.2)).property.1)
      (fun i _ => (W (x i.1,x i.2)).property.2)

theorem integrable_integrand (D : Digraph A) [DecidableRel D.Adj] (W : Tournamenton) :
    Integrable (tournamentonHomIntegrand D W) (Measure.pi fun _ => volume) := by
  apply Integrable.of_bound (measurable_integrand D W).aestronglyMeasurable 1
  exact Filter.Eventually.of_forall fun x => by
    simpa only [Real.norm_eq_abs,abs_of_nonneg (integrand_bounds D W x).1] using
      (integrand_bounds D W x).2

private theorem integrand_all_pairs (D : Digraph A) [DecidableRel D.Adj] (W : Tournamenton)
    (x : A → UnitInterval) : tournamentonHomIntegrand D W x =
    ∏ i, ∏ j, if D.Adj i j then (W (x i,x j) : ℝ) else 1 := by
  unfold tournamentonHomIntegrand digraphEdgeFinset
  rw [Finset.prod_filter,Fintype.prod_prod_type]

theorem joinAt_integrand (D : Digraph A) (G : Digraph B) [DecidableRel D.Adj]
    [DecidableRel G.Adj] (a : A) (b : B) (W : Tournamenton) (x : A ⊕ B → UnitInterval) :
    tournamentonHomIntegrand (joinAt D G a b) W x =
      (W (x (.inl a),x (.inr b)) : ℝ) *
      (tournamentonHomIntegrand D W (x ∘ Sum.inl) *
       tournamentonHomIntegrand G W (x ∘ Sum.inr)) := by
  let weight (i j : A ⊕ B) : ℝ := if (joinAt D G a b).Adj i j then W (x i,x j) else 1
  have ll (i j : A) : weight (.inl i) (.inl j) =
      if D.Adj i j then (W (x (.inl i),x (.inl j)) : ℝ) else 1 := by
    by_cases h : D.Adj i j <;> simp [weight, joinAt, h]
  have rr (i j : B) : weight (.inr i) (.inr j) =
      if G.Adj i j then (W (x (.inr i),x (.inr j)) : ℝ) else 1 := by
    by_cases h : G.Adj i j <;> simp [weight, joinAt, h]
  have rl (i : B) (j : A) : weight (.inr i) (.inl j) = 1 := by
    exact if_neg (by simp [joinAt])
  have lr (i : A) (j : B) : weight (.inl i) (.inr j) =
      if i = a ∧ j = b then (W (x (.inl i),x (.inr j)) : ℝ) else 1 := by
    by_cases h : i = a ∧ j = b <;> simp [weight, joinAt, h]
  have crossRow (i : A) : (∏ j : B, weight (.inl i) (.inr j)) =
      if i = a then (W (x (.inl a),x (.inr b)) : ℝ) else 1 := by
    simp_rw [lr]
    by_cases hi : i = a
    · subst i
      simp
    · simp [hi]
  rw [integrand_all_pairs]
  change (∏ i, ∏ j, weight i j) = _
  simp_rw [Fintype.prod_sum_type, Finset.prod_mul_distrib]
  simp [ll, rr, rl, crossRow, integrand_all_pairs, Function.comp_apply]
  ring

theorem joinAt_density (D : Digraph A) (G : Digraph B) [DecidableRel D.Adj]
    [DecidableRel G.Adj] (a : A) (b : B) (W : Tournamenton) :
    tournamentonHomDensity (joinAt D G a b) W =
    ∫ z : (A → UnitInterval) × (B → UnitInterval), (W (z.1 a,z.2 b) : ℝ) *
      (tournamentonHomIntegrand D W z.1 * tournamentonHomIntegrand G W z.2)
      ∂((Measure.pi fun _ => volume).prod (Measure.pi fun _ => volume)) := by
  unfold tournamentonHomDensity
  rw [← (measurePreserving_sumPiEquivProdPi_symm (fun _ : A ⊕ B => (volume : Measure UnitInterval))).integral_comp']
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun z => joinAt_integrand D G a b W _

private theorem bridge_integrable (D : Digraph A) (G : Digraph B) [DecidableRel D.Adj]
    [DecidableRel G.Adj] (a : A) (b : B) (W : Tournamenton) :
    Integrable (fun z : (A → UnitInterval) × (B → UnitInterval) =>
      (W (z.1 a,z.2 b) : ℝ) *
        (tournamentonHomIntegrand D W z.1 * tournamentonHomIntegrand G W z.2))
      ((Measure.pi fun _ => volume).prod (Measure.pi fun _ => volume)) :=
  weighted_integrable ((integrable_integrand D W).mul_prod (integrable_integrand G W))
    (W.measurable.comp (((measurable_pi_apply a).comp measurable_fst).prodMk
      ((measurable_pi_apply b).comp measurable_snd)))

private noncomputable def entering (D : Digraph A) [DecidableRel D.Adj] (a : A)
    (W : Tournamenton) (y : UnitInterval) : ℝ :=
  ∫ x : A → UnitInterval, (W (x a,y) : ℝ) * tournamentonHomIntegrand D W x
    ∂(Measure.pi fun _ => volume)

private noncomputable def leaving (D : Digraph A) [DecidableRel D.Adj] (a : A)
    (W : Tournamenton) (y : UnitInterval) : ℝ :=
  ∫ x : A → UnitInterval, (W (y,x a) : ℝ) * tournamentonHomIntegrand D W x
    ∂(Measure.pi fun _ => volume)

private theorem entering_measurable (D : Digraph A) [DecidableRel D.Adj] (a : A)
    (W : Tournamenton) : Measurable (entering D a W) := by
  let f (z : UnitInterval × (A → UnitInterval)) :=
    (W (z.2 a,z.1) : ℝ) * tournamentonHomIntegrand D W z.2
  have hf : Measurable f := (measurable_subtype_coe.comp
    (W.measurable.comp (((measurable_pi_apply a).comp measurable_snd).prodMk measurable_fst))).mul
    ((measurable_integrand D W).comp measurable_snd)
  exact (hf.stronglyMeasurable.integral_prod_right' (ν := Measure.pi fun _ => volume)).measurable

private theorem entering_nonneg (D : Digraph A) [DecidableRel D.Adj] (a : A)
    (W : Tournamenton) (y : UnitInterval) : 0 ≤ entering D a W y :=
  integral_nonneg fun x => mul_nonneg (W (x a,y)).property.1 (integrand_bounds D W x).1

private theorem leaving_nonneg (D : Digraph A) [DecidableRel D.Adj] (a : A)
    (W : Tournamenton) (y : UnitInterval) : 0 ≤ leaving D a W y :=
  integral_nonneg fun x => mul_nonneg (W (y,x a)).property.1 (integrand_bounds D W x).1

private theorem entering_norm (D : Digraph A) [DecidableRel D.Adj] (a : A)
    (W : Tournamenton) (y : UnitInterval) : ‖entering D a W y‖ ≤ 1 := by
  rw [Real.norm_eq_abs,abs_of_nonneg (entering_nonneg D a W y)]
  calc
    _ ≤ ∫ _x : A → UnitInterval, (1 : ℝ) ∂(Measure.pi fun _ => volume) :=
      integral_mono_of_nonneg (Filter.Eventually.of_forall fun x =>
        mul_nonneg (W (x a,y)).property.1 (integrand_bounds D W x).1) (integrable_const _)
        (Filter.Eventually.of_forall fun x => mul_le_one₀ (W (x a,y)).property.2
          (integrand_bounds D W x).1 (integrand_bounds D W x).2)
    _ = 1 := by simp

private theorem attached_product (D : Digraph A) [DecidableRel D.Adj] (a : A)
    (W : Tournamenton) (y : UnitInterval) :
    entering D a W y * leaving D a W y ≤ tournamentonHomDensity D W ^ 2 / 4 := by
  have hi := weighted_integrable (integrable_integrand D W)
    (W.measurable.comp ((measurable_pi_apply a).prodMk (measurable_const (a := y))))
  have ho := weighted_integrable (integrable_integrand D W)
    (W.measurable.comp ((measurable_const (a := y)).prodMk (measurable_pi_apply a)))
  dsimp only [Function.comp_apply] at hi ho
  have sum : entering D a W y + leaving D a W y = tournamentonHomDensity D W := by
    unfold entering leaving tournamentonHomDensity
    rw [← integral_add hi ho]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun x => by
      dsimp only
      rw [← add_mul,W.tournament,one_mul]
  rw [← sum]
  nlinarith only [sq_nonneg (entering D a W y-leaving D a W y)]

private theorem integrate_left_copy (D : Digraph A) (G : Digraph B) [DecidableRel D.Adj]
    [DecidableRel G.Adj] (a : A) (b : B) (W : Tournamenton) :
    tournamentonHomDensity (joinAt D G a b) W =
    ∫ y : B → UnitInterval, entering D a W (y b)*tournamentonHomIntegrand G W y
      ∂(Measure.pi fun _ => volume) := by
  rw [joinAt_density,integral_prod_symm _ (bridge_integrable D G a b W)]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun y => by simp [entering,← mul_assoc,integral_mul_const]

private theorem integrate_right_copy (D : Digraph A) (G : Digraph B) [DecidableRel D.Adj]
    [DecidableRel G.Adj] (a : A) (b : B) (W : Tournamenton) (f : (A → UnitInterval) → ℝ)
    (hf : Measurable f) (hle : ∀ x, ‖f x‖ ≤ 1) :
    (∫ x : A ⊕ B → UnitInterval, f (x ∘ Sum.inl) * tournamentonHomIntegrand (joinAt D G a b) W x
      ∂(Measure.pi fun _ => volume)) =
    ∫ x : A → UnitInterval, (f x*tournamentonHomIntegrand D W x) * leaving G b W (x a)
      ∂(Measure.pi fun _ => volume) := by
  let F (z : (A → UnitInterval) × (B → UnitInterval)) :=
    f z.1*((W (z.1 a,z.2 b) : ℝ)*(tournamentonHomIntegrand D W z.1*tournamentonHomIntegrand G W z.2))
  have hF : Integrable F ((Measure.pi fun _ => volume).prod (Measure.pi fun _ => volume)) :=
    (bridge_integrable D G a b W).bdd_mul (hf.comp measurable_fst).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => hle z.1)
  rw [← (measurePreserving_sumPiEquivProdPi_symm (fun _ : A ⊕ B => (volume : Measure UnitInterval))).integral_comp']
  calc
    _ = ∫ z, F z ∂((Measure.pi fun _ => volume).prod (Measure.pi fun _ => volume)) := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun z => congrArg (f z.1 * ·) (joinAt_integrand D G a b W _)
    _ = _ := by
      rw [integral_prod _ hF]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun x => by
        unfold leaving
        dsimp only
        rw [← integral_const_mul]
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun y => by dsimp [F]; ring

theorem opposite_copies_density (R : Digraph A) (D : Digraph B) [DecidableRel R.Adj]
    [DecidableRel D.Adj] (a : A) (b : B) (W : Tournamenton) :
    tournamentonHomDensity (joinAt D (joinAt R D a b) b (.inl a)) W ≤
    tournamentonHomDensity R W * (tournamentonHomDensity D W ^ 2 / 4) := by
  rw [integrate_left_copy]
  let f (x : A → UnitInterval) := entering D b W (x a)
  change (∫ y, f (y ∘ Sum.inl) * tournamentonHomIntegrand (joinAt R D a b) W y
    ∂(Measure.pi fun _ => volume)) ≤ _
  rw [integrate_right_copy R D a b W f ((entering_measurable D b W).comp (measurable_pi_apply a))
    (fun x => entering_norm D b W (x a))]
  rw [show tournamentonHomDensity R W = ∫ x, tournamentonHomIntegrand R W x
    ∂(Measure.pi fun _ => volume) from rfl, ← integral_mul_const]
  apply integral_mono_of_nonneg
  · exact Filter.Eventually.of_forall fun x => mul_nonneg
      (mul_nonneg (entering_nonneg D b W (x a)) (integrand_bounds R W x).1)
      (leaving_nonneg D b W (x a))
  · exact (integrable_integrand R W).mul_const _
  · exact Filter.Eventually.of_forall fun x => by
      change (entering D b W (x a)*_)*_ ≤ _
      rw [mul_comm (entering D b W (x a)),mul_assoc]
      exact mul_le_mul_of_nonneg_left (attached_product D b W (x a)) (integrand_bounds R W x).1

theorem identical_halves_density (D : Digraph A) [DecidableRel D.Adj] (a : A)
    (W : Tournamenton) : tournamentonHomDensity (joinAt D D a a) W =
    tournamentonHomDensity D W ^ 2 / 2 := by
  rw [joinAt_density]
  let μ : Measure (A → UnitInterval) := Measure.pi fun _ => volume
  let f := tournamentonHomIntegrand D W
  let g (z : (A → UnitInterval) × (A → UnitInterval)) :=
    (W (z.1 a,z.2 a) : ℝ) * (f z.1 * f z.2)
  have hf : Integrable f μ := integrable_integrand D W
  have hg : Integrable g (μ.prod μ) := weighted_integrable (hf.mul_prod hf)
    (W.measurable.comp (((measurable_pi_apply a).comp measurable_fst).prodMk
      ((measurable_pi_apply a).comp measurable_snd)))
  have hs : Integrable (fun z : (A → UnitInterval) × (A → UnitInterval) => g z.swap)
      (μ.prod μ) := hg.swap
  have hsum : (∫ z, g z ∂μ.prod μ) + (∫ z, g z.swap ∂μ.prod μ) = (∫ x, f x ∂μ)^2 := by
    rw [← integral_add hg hs, pow_two, ← integral_prod_mul (μ := μ) (ν := μ) f f]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun ⟨x,y⟩ => by
      dsimp [g]
      rw [mul_comm (f y) (f x), ← add_mul, W.tournament, one_mul]
  rw [integral_prod_swap g] at hsum
  change (∫ z, g z ∂μ.prod μ) = (∫ x, f x ∂μ)^2 / 2
  linarith

/-- Undirected gluing along one new edge between the distinguished roots. -/
def joinGraph (S : SimpleGraph A) (T : SimpleGraph B) (a : A) (b : B) : SimpleGraph (A ⊕ B) :=
  S.sum T ⊔ SimpleGraph.edge (.inl a) (.inr b)

theorem joinGraph_card (S : SimpleGraph A) (T : SimpleGraph B) (a : A) (b : B) :
    (joinGraph S T a b).edgeFinset.card = S.edgeFinset.card + T.edgeFinset.card + 1 := by
  have hc := (S.sum T).card_edgeFinset_sup_edge (s := Sum.inl a) (t := Sum.inr b)
    (by simp) (by simp)
  simp only [SimpleGraph.edgeFinset_card, ← Nat.card_eq_fintype_card] at hc ⊢
  rw [Nat.card_congr (SimpleGraph.edgeSetSumEquiv (G := S) (H := T)), Nat.card_sum] at hc
  exact hc

omit [Fintype A] [Fintype B] in
theorem joinAt_orientation {D : Digraph A} {G : Digraph B} {S : SimpleGraph A} {T : SimpleGraph B}
    (hD : D.IsOrientation S) (hG : G.IsOrientation T) (a : A) (b : B) :
    (joinAt D G a b).IsOrientation (joinGraph S T a b) := by
  constructor
  · rintro (i | i) (j | j) h
    · exact Or.inl (hD.1 _ _ h)
    · obtain ⟨rfl, rfl⟩ := h
      simp [joinGraph, SimpleGraph.edge_adj]
    · exact False.elim h
    · exact Or.inl (hG.1 _ _ h)
  · rintro (i | i) (j | j) h
    · apply hD.2
      simpa [joinGraph, SimpleGraph.edge_adj] using h
    · simpa [joinGraph, SimpleGraph.edge_adj, joinAt] using h
    · simpa [joinGraph, SimpleGraph.edge_adj, joinAt, and_comm] using h
    · apply hG.2
      simpa [joinGraph, SimpleGraph.edge_adj] using h

private theorem density_nonneg (D : Digraph A) [DecidableRel D.Adj] (W : Tournamenton) :
    0 ≤ tournamentonHomDensity D W := integral_nonneg fun x => (integrand_bounds D W x).1

/-- A fixed anti-Sidorenko orientation of a half gives one for its double. -/
theorem identical_halves_tas {D : Digraph A} {S : SimpleGraph A} (hD : D.IsOrientation S)
    (hd : ∀ W : Tournamenton, tournamentonHomDensity D W ≤ (1/2 : ℝ)^S.edgeFinset.card) (a : A) :
    (joinAt D D a a).IsOrientation (joinGraph S S a a) ∧ ∀ W : Tournamenton,
      tournamentonHomDensity (joinAt D D a a) W ≤ (1/2 : ℝ)^(joinGraph S S a a).edgeFinset.card := by
  refine ⟨joinAt_orientation hD hD _ _, fun W => ?_⟩
  rw [identical_halves_density, joinGraph_card]
  simp only [pow_add, pow_one, sq]
  have h := mul_self_le_mul_self (density_nonneg D W) (hd W)
  linarith

/-- Two copies attached at a common vertex extend any fixed anti-Sidorenko orientation. -/
theorem opposite_copies_tas {R : Digraph A} {D : Digraph B} {S : SimpleGraph A} {T : SimpleGraph B}
    (hR : R.IsOrientation S) (hD : D.IsOrientation T)
    (hr : ∀ W : Tournamenton, tournamentonHomDensity R W ≤ (1/2 : ℝ)^S.edgeFinset.card)
    (hd : ∀ W : Tournamenton, tournamentonHomDensity D W ≤ (1/2 : ℝ)^T.edgeFinset.card)
    (a : A) (b : B) :
    (joinAt D (joinAt R D a b) b (.inl a)).IsOrientation (joinGraph T (joinGraph S T a b) b (.inl a)) ∧
    ∀ W : Tournamenton, tournamentonHomDensity (joinAt D (joinAt R D a b) b (.inl a)) W ≤
      (1/2 : ℝ)^(joinGraph T (joinGraph S T a b) b (.inl a)).edgeFinset.card := by
  refine ⟨joinAt_orientation hD (joinAt_orientation hR hD _ _) _ _, fun W => ?_⟩
  apply (opposite_copies_density R D a b W).trans
  have hs := mul_self_le_mul_self (density_nonneg D W) (hd W)
  rw [sq]
  calc
    _ ≤ (1/2 : ℝ)^S.edgeFinset.card *
          (((1/2 : ℝ)^T.edgeFinset.card * (1/2 : ℝ)^T.edgeFinset.card)/4) :=
      mul_le_mul (hr W) (by linarith) (div_nonneg (mul_self_nonneg _) (by norm_num)) (by positivity)
    _ = _ := by simp only [joinGraph_card, pow_succ, pow_add]; ring

end Gluing

end TournamentonBranchPairing

namespace TournamentonTreeSymmetry

open scoped Classical
open SimpleGraph

variable {V : Type*} (G : SimpleGraph V)

private def automorphisms : Subgroup (Equiv.Perm V) where
  carrier := {f | ∀ u v, G.Adj (f u) (f v) ↔ G.Adj u v}
  one_mem' := fun _ _ => Iff.rfl
  mul_mem' {f g} hf hg u v := (hf (g u) (g v)).trans (hg u v)
  inv_mem' {f} hf u v := by simpa using (hf (f.symm u) (f.symm v)).symm

private def asIso (f : automorphisms G) : G ≃g G where
  toEquiv := f.val
  map_rel_iff' := f.property _ _

private def edgeAction : automorphisms G →* Equiv.Perm G.edgeSet where
  toFun f := (asIso G f).mapEdgeSet
  map_one' := by
    ext ⟨e,he⟩
    induction e using Sym2.inductionOn with | _ u v => rfl
  map_mul' f g := by
    ext ⟨e,he⟩
    induction e using Sym2.inductionOn with | _ u v => rfl

private theorem dvd_of_no_fixed {A : Type*} [Fintype A] (f : Equiv.Perm A) {p : ℕ}
    [Fact p.Prime] (hf : f^p = 1) (hn : ∀ a, f a ≠ a) : p ∣ Fintype.card A := by
  classical
  have hs : f.support = Finset.univ := Finset.eq_univ_of_forall (fun a => Equiv.Perm.mem_support.mpr (hn a))
  have hm := Equiv.Perm.card_compl_support_modEq (p := p) (n := 1) (σ := f) (by simpa using hf)
  simpa [hs, Nat.modEq_zero_iff_dvd] using hm.symm

/-- Some nonidentity automorphism fixes a vertex or preserves an unordered edge. -/
theorem fixed_vertex_or_edge [Fintype V] (ht : G.IsTree) (h : ¬ ∀ σ : G ≃g G, ∀ v, σ v = v) :
    ∃ σ : G ≃g G, (∃ v, σ v ≠ v) ∧ ((∃ u, σ u = u) ∨ (∃ e : G.edgeSet, σ.mapEdgeSet e = e)) := by
  classical
  push Not at h
  obtain ⟨τ, w, hw⟩ := h
  let g : automorphisms G := ⟨τ.toEquiv, fun _ _ => τ.map_rel_iff⟩
  have hne : g ≠ 1 := fun he => hw (congrArg (fun f : automorphisms G => f.val w) he)
  let : Fintype (automorphisms G) := Fintype.ofFinite _
  have hc := Fintype.one_lt_card_iff_nontrivial.mpr (show Nontrivial (automorphisms G) from ⟨g,1,hne⟩)
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd hc.ne'
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨f,hf⟩ := exists_prime_orderOf_dvd_card (G := automorphisms G) p hd
  have hn : f ≠ 1 := fun he => hp.ne_one (hf.symm.trans (he ▸ orderOf_one))
  have hpow : f ^ p = 1 := hf ▸ pow_orderOf_eq_one f
  refine ⟨asIso G f, ?_, ?_⟩
  · by_contra! hall
    apply hn
    exact Subtype.ext (Equiv.ext hall)
  · by_contra! hfix
    have hv := dvd_of_no_fixed f.val (p := p) (by simpa using congrArg (automorphisms G).subtype hpow) hfix.1
    have he := dvd_of_no_fixed (edgeAction G f) (p := p) (by simpa using congrArg (edgeAction G) hpow) hfix.2
    have hc := ht.card_edgeFinset
    rw [SimpleGraph.edgeFinset_card] at hc
    exact hp.not_dvd_one ((Nat.dvd_add_iff_right he).mpr (hc ▸ hv))

/-- A fixed vertex yields an adjacent fixed/moved pair. An invariant edge with
no fixed vertex exchanges its endpoints. -/
theorem symmetry_edge [Fintype V] (ht : G.IsTree) (h : ¬ ∀ σ : G ≃g G, ∀ v, σ v = v) :
    ∃ (σ : G ≃g G) (a b : V), G.Adj a b ∧ ((σ a = a ∧ σ b ≠ b) ∨ (σ a = b ∧ σ b = a)) := by
  classical
  obtain ⟨σ, ⟨w,hw⟩, hfix⟩ := fixed_vertex_or_edge G ht h
  by_cases hv : ∃ u, σ u = u
  · obtain ⟨u,hu⟩ := hv
    obtain ⟨walk⟩ := ht.connected.preconnected u w
    have cut {i j : V} (path : G.Walk i j) : σ i = i → σ j ≠ j →
        ∃ a b, G.Adj a b ∧ σ a = a ∧ σ b ≠ b := by
      induction path with
      | nil => exact fun hi hj => (hj hi).elim
      | @cons i v j adj path ih =>
        intro hi hj
        by_cases hv' : σ v = v
        · exact ih hv' hj
        · exact ⟨i,v,adj,hi,hv'⟩
    obtain ⟨a,b,hab,ha,hb⟩ := cut walk hu hw
    exact ⟨σ,a,b,hab,Or.inl ⟨ha,hb⟩⟩
  · obtain ⟨⟨e,he⟩,hs⟩ := hfix.resolve_left hv
    induction e using Sym2.inductionOn with
    | _ a b =>
      have eq : s(σ a,σ b) = s(a,b) := congrArg Subtype.val hs
      rcases Sym2.eq_iff.mp eq with ⟨ha,_⟩ | swap
      · exact (hv ⟨a,ha⟩).elim
      · exact ⟨σ,a,b,he,Or.inr swap⟩

private theorem propagate {P : V → Prop} (step : ∀ {u v}, G.Adj u v → P u → P v)
    {u v : V} (h : G.Reachable u v) (hu : P u) : P v := by
  obtain ⟨w⟩ := h
  induction w with
  | nil => exact hu
  | cons adj _ ih => exact ih (step adj hu)

/-- The vertices reachable from the far root after cutting the edge `ab`. -/
def side (a b : V) : Set V := {v | (G.deleteEdges {s(a,b)}).Reachable b v}

theorem root_mem_side (a b : V) : b ∈ side G a b := .refl _

theorem root_notMem_side (ht : G.IsTree) {a b : V} (hab : G.Adj a b) : a ∉ side G a b :=
  fun h => isBridge_iff.mp ((isAcyclic_iff_forall_isBridge.mp ht.isAcyclic) hab) h.symm

theorem crossing_side (ht : G.IsTree) {a b i j : V} (hab : G.Adj a b)
    (hij : G.Adj i j) (hi : i ∉ side G a b) (hj : j ∈ side G a b) : i = a ∧ j = b := by
  by_cases he : s(i,j) = s(a,b)
  · rcases Sym2.eq_iff.mp he with h | ⟨rfl,rfl⟩
    · exact h
    · exact (root_notMem_side G ht hab hj).elim
  · have e : (G.deleteEdges {s(a,b)}).Adj i j := deleteEdges_adj.mpr ⟨hij,he⟩
    exact (hi (hj.trans e.symm.reachable)).elim

theorem side_partition (ht : G.IsTree) {a b : V} (hab : G.Adj a b) (v : V) :
    v ∈ side G b a ↔ v ∉ side G a b := by
  let H := G.deleteEdges {s(a,b)}
  have hs : v ∈ side G b a ↔ H.Reachable a v := by
    change (G.deleteEdges {s(b,a)}).Reachable a v ↔ _
    rw [Sym2.eq_swap (a := b) (b := a)]
  rw [hs]
  have hsep := root_notMem_side G ht hab
  constructor
  · exact fun h₁ h₂ => hsep (h₂.trans h₁.symm)
  · intro hv
    have cover : H.Reachable a v ∨ H.Reachable b v := by
      apply propagate G (P := fun i => H.Reachable a i ∨ H.Reachable b i) _ (ht.connected.preconnected a v) (Or.inl (.refl _))
      intro i j hij hi
      by_cases he : s(i,j) = s(a,b)
      · rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        · exact Or.inr (.refl _)
        · exact Or.inl (.refl _)
      · have adj : H.Adj i j := deleteEdges_adj.mpr ⟨hij,he⟩
        exact hi.imp (·.trans adj.reachable) (·.trans adj.reachable)
    exact cover.resolve_right hv

theorem different_sides (ht : G.IsTree) {a b c : V} (hb : G.Adj a b) (hc : G.Adj a c)
    (hne : b ≠ c) {v : V} (hv : v ∈ side G a b) : v ∉ side G a c := by
  have ha := root_notMem_side G ht hc
  have hbc : b ∉ side G a c := fun h => hne (crossing_side G ht hc hb ha h).2
  have result : v ∈ side G a b ∧ v ∉ side G a c := by
    apply propagate (G.deleteEdges {s(a,b)}) (P := fun i => i ∈ side G a b ∧ i ∉ side G a c) _ hv
      ⟨root_mem_side G a b,hbc⟩
    intro i j hij hi
    refine ⟨hi.1.trans hij.reachable, fun hj => ?_⟩
    have he := crossing_side G ht hc (deleteEdges_adj.mp hij).1 hi.2 hj
    exact root_notMem_side G ht hb (he.1 ▸ hi.1)
  exact result.2

theorem side_under_iso (σ : G ≃g G) (a b v : V) : v ∈ side G a b ↔ σ v ∈ side G (σ a) (σ b) := by
  have forward (f : G ≃g G) (i j k : V) (hk : k ∈ side G i j) : f k ∈ side G (f i) (f j) := by
    let hom : G.deleteEdges {s(i,j)} →g G.deleteEdges {s(f i,f j)} := {
      toFun := f
      map_rel' := by
        intro u v huv
        rw [deleteEdges_adj] at huv ⊢
        refine ⟨f.map_rel_iff.mpr huv.1, fun h => huv.2 ?_⟩
        simpa only [Set.mem_singleton_iff, Sym2.eq_iff, EmbeddingLike.apply_eq_iff_eq] using h }
    exact hk.map hom
  exact ⟨forward σ a b v, fun hv => by simpa using forward σ.symm _ _ _ hv⟩

/-- In a connected tree, a set whose entering edges share an endpoint induces a tree. -/
theorem portal_tree (ht : G.IsTree) (U : Set V) (a : U)
    (portal : ∀ i j, i ∉ U → j ∈ U → G.Adj i j → j = a.val) : (G.induce U).IsTree := by
  classical
  let proj (v : V) : U := if hv : v ∈ U then ⟨v,hv⟩ else a
  have edge {i j : V} (hij : G.Adj i j) : (G.induce U).Reachable (proj i) (proj j) := by
    by_cases hi : i ∈ U <;> by_cases hj : j ∈ U
    · simpa only [proj, dif_pos hi, dif_pos hj] using
        (show (G.induce U).Adj ⟨i,hi⟩ ⟨j,hj⟩ from hij).reachable
    · have he : (⟨i,hi⟩ : U) = a := Subtype.ext (portal _ _ hj hi hij.symm)
      simp [proj, hi, hj, he]
    · have he : (⟨j,hj⟩ : U) = a := Subtype.ext (portal _ _ hi hj hij)
      simp [proj, hi, hj, he]
    · simp [proj, hi, hj]
  let : Nonempty U := ⟨a⟩
  refine ⟨⟨?_⟩, ht.isAcyclic.induce _⟩
  intro u v
  have result := propagate G (P := fun x => (G.induce U).Reachable (proj u.val) (proj x))
    (fun hadj h => h.trans (edge hadj)) (ht.connected.preconnected u.val v.val) (.refl _)
  simpa [proj, u.property, v.property] using result

private abbrev glued {I J : Type*} (S : SimpleGraph I) (T : SimpleGraph J) (i : I) (j : J) :=
  TournamentonBranchPairing.joinGraph S T i j

/-- Build an isomorphism by exhibiting the two vertex embeddings and the only cross edge. -/
private def gluedIso {I J : Type*} {S : SimpleGraph I} {T : SimpleGraph J} (a : I) (b : J)
    (e : I ⊕ J ≃ V) (ll : ∀ i j, G.Adj (e (.inl i)) (e (.inl j)) ↔ S.Adj i j)
    (rr : ∀ i j, G.Adj (e (.inr i)) (e (.inr j)) ↔ T.Adj i j)
    (lr : ∀ i j, G.Adj (e (.inl i)) (e (.inr j)) ↔ i = a ∧ j = b) : glued S T a b ≃g G where
  toEquiv := e
  map_rel_iff' := by
    rintro (i|i) (j|j)
    · simpa [glued, TournamentonBranchPairing.joinGraph, SimpleGraph.edge_adj] using ll i j
    · simpa [glued, TournamentonBranchPairing.joinGraph, SimpleGraph.edge_adj] using lr i j
    · rw [G.adj_comm]
      simpa [glued, TournamentonBranchPairing.joinGraph, SimpleGraph.edge_adj, and_comm] using lr j i
    · simpa [glued, TournamentonBranchPairing.joinGraph, SimpleGraph.edge_adj] using rr i j

/-- An automorphism interchanging the endpoints of an edge gives two isomorphic rooted halves. -/
theorem swapped_halves [Fintype V] (ht : G.IsTree) (σ : G ≃g G) {a b : V}
    (hab : G.Adj a b) (ha : σ a = b) (hb : σ b = a) :
    ∃ (U : Set V) (r : U), (G.induce U).IsTree ∧ Fintype.card U < Fintype.card V ∧
      Nonempty (glued (G.induce U) (G.induce U) r r ≃g G) := by
  classical
  let U := side G a b
  let r : U := ⟨b,root_mem_side G a b⟩
  have hmap (v : V) : v ∈ U ↔ σ v ∉ U := by
    rw [← side_partition G ht hab]
    simpa [U,ha,hb] using side_under_iso G σ a b v
  let f : U ≃ {v // v ∉ U} := σ.toEquiv.subtypeEquiv hmap
  let e : U ⊕ U ≃ V := ((Equiv.refl U).sumCongr f).trans (Equiv.sumCompl (· ∈ U))
  have portal (i j : V) (hi : i ∉ U) (hj : j ∈ U) (hij : G.Adj i j) : j = r.val :=
    (crossing_side G ht hab hij hi hj).2
  refine ⟨U,r,portal_tree G ht U r portal,Fintype.card_subtype_lt (root_notMem_side G ht hab),⟨?_⟩⟩
  apply gluedIso G r r e
  · exact fun _ _ => Iff.rfl
  · exact fun _ _ => σ.map_rel_iff
  · intro i j
    change G.Adj i.val (σ j.val) ↔ i = r ∧ j = r
    constructor
    · intro hij
      obtain ⟨h₁,h₂⟩ := crossing_side G ht hab hij.symm ((hmap j.val).mp j.property) i.property
      exact ⟨Subtype.ext h₂, Subtype.ext (σ.injective (h₁.trans hb.symm))⟩
    · rintro ⟨rfl,rfl⟩
      change G.Adj b (σ b)
      rwa [hb, G.adj_comm]

/-- A fixed vertex and a moved neighbor give two interchangeable branches and a nonempty remainder. -/
theorem two_branches [Fintype V] (ht : G.IsTree) (σ : G ≃g G) {a b : V}
    (hab : G.Adj a b) (ha : σ a = a) (hb : σ b ≠ b) :
    ∃ (U R : Set V) (u : U) (r : R),
      (G.induce U).IsTree ∧ (G.induce R).IsTree ∧ Fintype.card U < Fintype.card V ∧
      Fintype.card R < Fintype.card V ∧
      Nonempty (glued (G.induce U) (glued (G.induce R) (G.induce U) r u) u (.inl r) ≃g G) := by
  classical
  let c := σ b
  have hc : G.Adj a c := ha ▸ σ.map_rel_iff.mpr hab
  let U := side G a b
  let K := side G a c
  let R : Set V := {i | i ∉ U ∧ i ∉ K}
  let C : Set V := Uᶜ
  let u : U := ⟨b,root_mem_side G a b⟩
  let r : R := ⟨a,root_notMem_side G ht hab,root_notMem_side G ht hc⟩
  have hmap (v : V) : v ∈ U ↔ σ v ∈ K := by simpa [U,K,c,ha] using side_under_iso G σ a b v
  have dis {v : V} (hv : v ∈ K) : v ∉ U := different_sides G ht hc hab hb hv
  have pu (i j : V) (hi : i ∉ U) (hj : j ∈ U) (hij : G.Adj i j) : j = u.val :=
    (crossing_side G ht hab hij hi hj).2
  have pr (i j : V) (hi : i ∉ R) (hj : j ∈ R) (hij : G.Adj i j) : j = r.val := by
    by_cases h : i ∈ U
    · exact (crossing_side G ht hab hij.symm hj.1 h).1
    · exact (crossing_side G ht hc hij.symm hj.2 (by by_contra hn; exact hi ⟨h,hn⟩)).1
  have hsize (S : Set V) (i : V) (hi : i ∉ S) : Fintype.card S < Fintype.card V :=
    Fintype.card_subtype_lt hi
  refine ⟨U,R,u,r,portal_tree G ht U u pu,portal_tree G ht R r pr,
    Fintype.card_subtype_lt (root_notMem_side G ht hab),hsize R b (fun h => h.1 u.property),?_⟩
  let left (z : R) : C := ⟨z.val,z.property.1⟩
  let right (z : U) : C := ⟨σ z.val,dis ((hmap z.val).mp z.property)⟩
  let f : R ⊕ U → C := Sum.elim left right
  have finj : Function.Injective f := by
    rintro (i|i) (j|j) h
    · exact congrArg Sum.inl (Subtype.ext (congrArg (fun z : C => z.val) h))
    · exact (i.property.2 ((congrArg (fun z : C => z.val) h).symm ▸ (hmap j.val).mp j.property)).elim
    · exact (j.property.2 ((congrArg (fun z : C => z.val) h) ▸ (hmap i.val).mp i.property)).elim
    · exact congrArg Sum.inr (Subtype.ext (σ.injective (congrArg (fun z : C => z.val) h)))
  have fsur : Function.Surjective f := by
    intro z
    by_cases h : z.val ∈ K
    · have hu : σ.symm z.val ∈ U := (hmap _).mpr (by simpa using h)
      exact ⟨.inr ⟨_,hu⟩,Subtype.ext (σ.apply_symm_apply _)⟩
    · exact ⟨.inl ⟨z.val,z.property,h⟩,rfl⟩
  let e₂ := Equiv.ofBijective f ⟨finj,fsur⟩
  let inner : glued (G.induce R) (G.induce U) r u ≃g G.induce C := gluedIso _ r u e₂
    (fun _ _ => Iff.rfl) (fun _ _ => σ.map_rel_iff) (by
      intro i j
      change G.Adj i.val (σ j.val) ↔ i = r ∧ j = u
      constructor
      · intro h
        obtain ⟨h₁,h₂⟩ := crossing_side G ht hc h i.property.2 ((hmap j.val).mp j.property)
        exact ⟨Subtype.ext h₁,Subtype.ext (σ.injective h₂)⟩
      · rintro ⟨rfl,rfl⟩
        exact hc)
  let e := ((Equiv.refl U).sumCongr e₂).trans (Equiv.sumCompl (· ∈ U))
  refine ⟨gluedIso G u (.inl r) e (fun _ _ => Iff.rfl) (fun _ _ => inner.map_rel_iff) ?_⟩
  intro i j
  change G.Adj i.val (e₂ j).val ↔ i = u ∧ j = .inl r
  constructor
  · intro h
    obtain ⟨h₁,h₂⟩ := crossing_side G ht hab h.symm (e₂ j).property i.property
    exact ⟨Subtype.ext h₂,e₂.injective (Subtype.ext h₁)⟩
  · rintro ⟨rfl,rfl⟩
    exact hab.symm

end TournamentonTreeSymmetry

open scoped Classical

open OMA.R_SidorenkoConjecture_tournament_anti_sidorenko_trees_conjecture_tournamenton_R2

namespace TournamentonSymmetricStep

/-- Transport a fixed orientation and its bound along a graph isomorphism. -/
private theorem transport_tas {U V : Type*} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
    {S : SimpleGraph U} {T : SimpleGraph V} [DecidableRel S.Adj] [DecidableRel T.Adj] (i : S ≃g T)
    (D : Digraph U) (hor : D.IsOrientation S)
    (hW : ∀ W : Tournamenton, tournamentonHomDensity D W ≤ (1/2 : ℝ)^S.edgeFinset.card) :
    ∃ D' : Digraph V, D'.IsOrientation T ∧ ∀ W : Tournamenton,
      tournamentonHomDensity D' W ≤ (1/2 : ℝ)^T.edgeFinset.card := by
  refine ⟨⟨fun u v => D.Adj (i.symm u) (i.symm v)⟩, ⟨?_,?_⟩, ?_⟩
  · intro u v h
    exact i.symm.map_rel_iff.mp (hor.1 _ _ h)
  · intro u v h
    exact hor.2 _ _ (i.symm.map_rel_iff.mpr h)
  · intro W
    rw [density_comap i.symm.toEquiv D _ (fun _ _ => Iff.rfl), ← i.card_edgeFinset_eq]
    exact hW W

/-- On a symmetric tree, smaller trees supply both halves or the common branch and its remainder. -/
theorem symmetric_step {V : Type} [Fintype V] [DecidableEq V] (T : SimpleGraph V)
    [DecidableRel T.Adj] (ht : T.IsTree) (hs : ¬ ∀ σ : T ≃g T, ∀ v, σ v = v)
    (ih : ∀ {U : Type} [Fintype U] [DecidableEq U] (S : SimpleGraph U) [DecidableRel S.Adj],
      S.IsTree → Fintype.card U < Fintype.card V → ∃ D : Digraph U, D.IsOrientation S ∧
        ∀ W : Tournamenton, tournamentonHomDensity D W ≤ (1/2 : ℝ)^S.edgeFinset.card) :
    ∃ D : Digraph V, D.IsOrientation T ∧ ∀ W : Tournamenton,
      tournamentonHomDensity D W ≤ (1/2 : ℝ)^T.edgeFinset.card := by
  classical
  obtain ⟨σ,a,b,hab,h⟩ := TournamentonTreeSymmetry.symmetry_edge T ht hs
  rcases h with ⟨ha,hb⟩ | ⟨ha,hb⟩
  · obtain ⟨U,R,u,r,hU,hR,nU,nR,⟨iso⟩⟩ := TournamentonTreeSymmetry.two_branches T ht σ hab ha hb
    obtain ⟨D,hD,hd⟩ := ih (T.induce U) hU nU
    obtain ⟨L,hL,hl⟩ := ih (T.induce R) hR nR
    obtain ⟨ho,hw⟩ := TournamentonBranchPairing.opposite_copies_tas hL hD (by simpa only [SimpleGraph.edgeFinset_card, ← Nat.card_eq_fintype_card] using hl) (by simpa only [SimpleGraph.edgeFinset_card, ← Nat.card_eq_fintype_card] using hd) r u
    apply transport_tas iso _ ho
    simpa only [TournamentonTreeSymmetry.glued, SimpleGraph.edgeFinset_card, ← Nat.card_eq_fintype_card] using hw
  · obtain ⟨U,u,hU,nU,⟨iso⟩⟩ := TournamentonTreeSymmetry.swapped_halves T ht σ hab ha hb
    obtain ⟨D,hD,hd⟩ := ih (T.induce U) hU nU
    obtain ⟨ho,hw⟩ := TournamentonBranchPairing.identical_halves_tas hD (by simpa only [SimpleGraph.edgeFinset_card, ← Nat.card_eq_fintype_card] using hd) u
    apply transport_tas iso _ ho
    simpa only [TournamentonTreeSymmetry.glued, SimpleGraph.edgeFinset_card, ← Nat.card_eq_fintype_card] using hw

end TournamentonSymmetricStep

theorem OMA.solution : OMA.R_SidorenkoConjecture_tournament_anti_sidorenko_trees_conjecture_tournamenton_R2.H3 := by
  intro V _ _ T _ ht _ hs ih
  exact TournamentonSymmetricStep.symmetric_step T ht hs ih
