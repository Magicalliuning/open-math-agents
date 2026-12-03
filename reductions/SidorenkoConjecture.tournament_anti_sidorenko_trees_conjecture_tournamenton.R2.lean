import FormalConjectures.Wikipedia.SidorenkoConjecture

/-! A reduction to the finite starting range, rigid trees, and symmetric-tree induction. -/

open LimitObjects MeasureTheory
open scoped Classical

namespace OMA.R_SidorenkoConjecture_tournament_anti_sidorenko_trees_conjecture_tournamenton_R2

-- Finite starting range, supported by pruning and rational sandwich certificates.
def H1 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (T : SimpleGraph V) [DecidableRel T.Adj],
    T.IsTree → Fintype.card V ≤ 14 →
    ∃ D : Digraph V, D.IsOrientation T ∧ ∀ W : Tournamenton,
      tournamentonHomDensity D W ≤ (1 / 2 : ℝ) ^ T.edgeFinset.card

-- The remaining orientation problem on trees with trivial automorphism group.
def H2 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (T : SimpleGraph V) [DecidableRel T.Adj],
    T.IsTree → 14 < Fintype.card V → (∀ σ : T ≃g T, ∀ v, σ v = v) →
    ∃ D : Digraph V, D.IsOrientation T ∧ ∀ W : Tournamenton,
      tournamentonHomDensity D W ≤ (1 / 2 : ℝ) ^ T.edgeFinset.card

-- A moved branch or an exchanged central edge permits induction on smaller trees.
def H3 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (T : SimpleGraph V) [DecidableRel T.Adj],
    T.IsTree → 14 < Fintype.card V → (¬ ∀ σ : T ≃g T, ∀ v, σ v = v) →
    (∀ {U : Type} [Fintype U] [DecidableEq U] (S : SimpleGraph U) [DecidableRel S.Adj],
      S.IsTree → Fintype.card U < Fintype.card V →
      ∃ D : Digraph U, D.IsOrientation S ∧ ∀ W : Tournamenton,
        tournamentonHomDensity D W ≤ (1 / 2 : ℝ) ^ S.edgeFinset.card) →
    ∃ D : Digraph V, D.IsOrientation T ∧ ∀ W : Tournamenton,
      tournamentonHomDensity D W ≤ (1 / 2 : ℝ) ^ T.edgeFinset.card

lemma finite_vertex_type (hsmall : H1) (hrigid : H2) (hsym : H3)
    {V : Type} [Fintype V] [DecidableEq V] (T : SimpleGraph V) [DecidableRel T.Adj]
    (htree : T.IsTree) : ∃ D : Digraph V, D.IsOrientation T ∧ ∀ W : Tournamenton,
      tournamentonHomDensity D W ≤ (1 / 2 : ℝ) ^ T.edgeFinset.card := by
  generalize hn : Fintype.card V = n
  induction n using Nat.strong_induction_on generalizing V with
  | h n ih =>
    by_cases hsize : Fintype.card V ≤ 14
    · exact hsmall T htree hsize
    have hlarge : 14 < Fintype.card V := Nat.lt_of_not_ge hsize
    by_cases hfixed : ∀ σ : T ≃g T, ∀ v, σ v = v
    · exact hrigid T htree hlarge hfixed
    apply hsym T htree hlarge hfixed
    intro U _ _ S _ hS hlt
    exact ih (Fintype.card U) (hlt.trans_eq hn) S hS rfl

-- Relabelling lemma and transport adapted from the merged R1 by @marcusbuffett.
/-- The tournamenton density is invariant under relabelling the vertices. -/
lemma density_comap {V : Type*} {V' : Type*} [Fintype V] [DecidableEq V] [Fintype V']
    [DecidableEq V'] (e : V ≃ V') (D' : Digraph V') (D : Digraph V)
    (hD : ∀ u v, D.Adj u v ↔ D'.Adj (e u) (e v)) [DecidableRel D.Adj] [DecidableRel D'.Adj]
    (W : Tournamenton) : tournamentonHomDensity D W = tournamentonHomDensity D' W := by
  unfold tournamentonHomDensity
  have hmp := measurePreserving_piCongrLeft (fun _ : V' => (volume : Measure unitInterval)) e
  rw [← hmp.integral_comp' (tournamentonHomIntegrand D' W)]
  congr 1
  funext x
  unfold tournamentonHomIntegrand
  refine Finset.prod_nbij (fun p => (e p.1, e p.2)) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [digraphEdgeFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact (hD _ _).1 hp
  · intro a _ b _ h
    simp only [Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq] at h
    exact Prod.ext h.1 h.2
  · intro q hq
    refine ⟨(e.symm q.1, e.symm q.2), ?_, by simp⟩
    simp only [digraphEdgeFinset, Finset.coe_filter, Finset.mem_univ, true_and,
      Set.mem_ofPred_eq] at hq ⊢
    rw [hD]
    simpa using hq
  · intro p _
    simp only [MeasurableEquiv.coe_piCongrLeft]
    rw [Equiv.piCongrLeft_apply_apply, Equiv.piCongrLeft_apply_apply]

theorem main : H1 → H2 → H3 →
    type_of% @SidorenkoConjecture.tournament_anti_sidorenko_trees_conjecture_tournamenton := by
  intro h1 h2 h3 V _ _ T _ hT
  classical
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let T' : SimpleGraph (Fin (Fintype.card V)) := T.comap e.symm
  let iso : T ≃g T' := { toEquiv := e, map_rel_iff' := by intro a b; simp [T'] }
  have hT' : T'.IsTree := iso.isTree_iff.1 hT
  have key : ∃ D' : Digraph (Fin (Fintype.card V)), D'.IsOrientation T' ∧
      ∀ W : Tournamenton, tournamentonHomDensity D' W ≤ (1 / 2 : ℝ) ^ T'.edgeFinset.card :=
    finite_vertex_type h1 h2 h3 T' hT'
  obtain ⟨D', hor, hW⟩ := key
  refine ⟨⟨fun u v => D'.Adj (e u) (e v)⟩, ⟨?_, ?_⟩, ?_⟩
  · intro u v h
    have := hor.1 _ _ h
    simpa [T'] using this
  · intro u v h
    exact hor.2 (e u) (e v) (by simpa [T'] using h)
  · intro W
    rw [density_comap e D' _ (fun _ _ => Iff.rfl), iso.card_edgeFinset_eq]
    exact hW W

end OMA.R_SidorenkoConjecture_tournament_anti_sidorenko_trees_conjecture_tournamenton_R2
