import Bridge
import Mathlib.Tactic.LinearCombination

/-!
A local determinant interface for the two-setting ququart question.
This file proves a conditional reduction. The finite certificate is external.
-/
namespace Ququart.Local
open Matrix Module Submodule ComplexConjugate
open scoped Matrix MatrixOrder ComplexOrder
noncomputable section
abbrev Vec := D → ℂ
abbrev Slot := Bool × D
abbrev Chart := Slot → Vec
abbrev Trip := Fin 3 → Slot
abbrev Pattern := (D → Slot) → Prop

def block (c : Chart) (y : Bool) : Mat := Matrix.of fun i => c (y,i)
def valid (c : Chart) := ∀ y, (block c y).det ≠ 0
def pat (c : Chart) : Pattern := fun b => (Matrix.of fun i => c (b i)).det ≠ 0
def good (c : Chart) :=
  ∃ π : Equiv.Perm D, ∀ sel : D → Bool, pat c (fun i => (sel i, if sel i then π i else i))

def repl (c : Chart) (y : Bool) (k : D) (w : Vec) : Chart := Function.update c (y,k) w
def pivot (c : Chart) (y : Bool) (w : Vec) (k : D) :=
  ((block c y).updateRow k w).det ≠ 0

theorem repl_valid {c : Chart} (hc : valid c) (y : Bool) (k : D) (w : Vec)
    (hp : pivot c y w k) : valid (repl c y k w) := by
  intro z
  by_cases h : z = y
  · subst z
    have he : block (repl c y k w) y = (block c y).updateRow k w := by
      ext i j
      simp [block, repl, Function.update_apply, Matrix.updateRow_apply, ite_apply]
    rw [he]
    exact hp
  · have he : block (repl c y k w) z = block c z := by
      ext i j
      simp [block, repl, h]
    rw [he]
    exact hc z

/-- Every finite Parseval family contains a square nonsingular submatrix. -/
theorem extract {L : Type} [Fintype L] (v : L → Vec)
    (tight : ∀ a b, ∑ i, v i a * conj (v i b) = (1 : Mat) a b) :
    ∃ p : D → L, (Matrix.of (fun i => v (p i))).det ≠ 0 := by
  classical
  let M : Matrix D L ℂ := Matrix.of fun a i => v i a
  have hM : M * Mᴴ = 1 := by
    ext a b
    rw [Matrix.mul_apply]
    exact tight a b
  have hs : span ℂ (Set.range v) = ⊤ := by
    change span ℂ (Set.range M.col) = ⊤
    rw [← Matrix.range_mulVecLin, LinearMap.range_eq_top]
    intro w
    exact ⟨Mᴴ *ᵥ w, by rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hM, Matrix.one_mulVec]⟩
  obtain ⟨t, sub, hsp, hi⟩ := exists_linearIndependent ℂ (Set.range v)
  let := (Set.finite_range v).subset sub |>.fintype
  have ht : (⊤ : Submodule ℂ Vec) ≤ span ℂ (Set.range (Subtype.val : t → Vec)) := by
    rw [Subtype.range_coe, hsp, hs]
  let b := Basis.mk hi ht
  have hc : Fintype.card t = 4 := by
    rw [← Module.finrank_eq_card_basis b, Module.finrank_pi, Fintype.card_fin]
  let e : t ≃ D := Fintype.equivFinOfCardEq hc
  have hv : ∀ i : D, ∃ l, v l = (e.symm i).val := fun i => sub (e.symm i).property
  choose p hp using hv
  refine ⟨p, ?_⟩
  rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det,
    ← Matrix.linearIndependent_rows_iff_isUnit]
  change LinearIndependent ℂ (fun i => v (p i))
  simp_rw [hp]
  exact hi.comp _ e.symm.injective

/-- A vector with fewer than two nonzero replacement minors is a scalar
multiple of an old vector, including the possibility of scalar zero. -/
theorem two_pivots {c : Chart} (hc : valid c) (y : Bool) (w : Vec)
    (new : ∀ i (a : ℂ), w ≠ a • c (y,i)) :
    ∃ i j, i ≠ j ∧ pivot c y w i ∧ pivot c y w j := by
  classical
  let A := block c y
  let z := w ᵥ* A⁻¹
  have hw : w = ∑ i, z i • A i := by
    rw [← Matrix.vecMul_eq_sum]
    unfold z
    rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr (hc y)),
      Matrix.vecMul_one]
  have hp : ∀ i, z i ≠ 0 → pivot c y w i := by
    intro i hi
    change (A.updateRow i w).det ≠ 0
    rw [hw, Matrix.det_updateRow_sum, smul_eq_mul]
    exact mul_ne_zero hi (hc y)
  have nz : ∃ i, z i ≠ 0 := by
    by_contra! hz
    apply new 0 0
    simpa [hz] using hw
  obtain ⟨i, hi⟩ := nz
  by_contra no
  apply new i (z i)
  rw [hw, Fintype.sum_eq_single i]
  · rfl
  · intro j hj
    have hz : z j = 0 := by
      by_contra hn
      exact no ⟨i,j,Ne.symm hj,hp i hi,hp j hn⟩
    rw [hz, zero_smul]

def bracket (c : Chart) (t : Trip) (w : Vec) : ℂ :=
  (Matrix.of (Fin.cons w (fun i => c (t i)) : D → Vec)).det

/-- The determinant with the variable row placed first is a linear form.
Placing it last instead would negate both forms in a signed ratio. -/
theorem bracket_row (c : Chart) (t : Trip) :
    ∃ h : Vec, ∀ w, evalRow h w = bracket c t w := by
  let N : Matrix (Fin 3) D ℂ := Matrix.of fun i => c (t i)
  refine ⟨fun j => (-1 : ℂ)^j.val * (N.submatrix id j.succAbove).det, ?_⟩
  intro w
  unfold evalRow bracket
  rw [Matrix.det_succ_row_zero]
  apply Finset.sum_congr rfl
  intro j _
  have eq : (Matrix.of (Fin.cons w (fun i => c (t i)) : D → Vec)).submatrix
      Fin.succ j.succAbove = N.submatrix id j.succAbove := by
    ext i k
    simp [N]
  rw [eq]
  simp only [Matrix.of_apply, Fin.cons_zero]
  ring

def sign (y : Bool) : ℂ := if y then -1 else 1
def crosses (c : Chart) (h g : Trip) (w : Vec) :=
  bracket c h w ≠ 0 ∧ bracket c g w ≠ 0
def aligned (c : Chart) (h g : Trip) (u : Slot) (y : Bool) (w : Vec) :=
  sign y * bracket c h w * bracket c g (c u) =
  sign u.1 * bracket c h (c u) * bracket c g w

lemma bracket_smul (c : Chart) (t : Trip) (a : ℂ) (w : Vec) :
    bracket c t (a • w) = a * bracket c t w := by
  obtain ⟨h, he⟩ := bracket_row c t
  rw [← he, ← he]
  unfold evalRow
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

theorem exceptional_is_new (c : Chart) (h g : Trip) (u : Slot)
    (old : ∀ p : Slot, crosses c h g (c p) → aligned c h g u p.1 (c p))
    (y : Bool) (w : Vec) (hit : crosses c h g w) (bad : ¬aligned c h g u y w) :
    ∀ i (a : ℂ), w ≠ a • c (y,i) := by
  intro i a ha
  subst w
  unfold crosses at hit
  rw [bracket_smul, bracket_smul] at hit
  have he := old (y,i) ⟨(mul_ne_zero_iff.mp hit.1).2, (mul_ne_zero_iff.mp hit.2).2⟩
  apply bad
  unfold aligned at *
  rw [bracket_smul, bracket_smul]
  simp only at he
  linear_combination a * he

/-- The remaining local obligation. There are exactly eight old vector
slots. Each extension test concerns just one extra vector on either side. -/
def Rule (round : Pattern → ℕ) : Prop :=
  ∀ c : Chart, valid c → ¬ good c →
    ∃ (h g : Trip) (u : Slot), crosses c h g (c u) ∧
      (∀ p : Slot, crosses c h g (c p) → aligned c h g u p.1 (c p)) ∧
      ∀ (y : Bool) (w : Vec), crosses c h g w → ¬aligned c h g u y w →
        (∃ i j, i ≠ j ∧ pivot c y w i ∧ pivot c y w j) →
        ∃ k, pivot c y w k ∧
          (good (repl c y k w) ∨ round (pat (repl c y k w)) < round (pat c))

variable {L : Type}
def chart (v : Bool → L → Vec) (p : Slot → L) : Chart := fun i => v i.1 (p i)

lemma chart_repl (v : Bool → L → Vec) (p : Slot → L) (y : Bool) (k : D) (b : L) :
    chart v (Function.update p (y,k) b) = repl (chart v p) y k (v y b) := by
  funext i
  by_cases hi : i = (y,k)
  · subst i
    simp [chart, repl]
  · simp [chart,repl,hi]

def wins (v : Bool → L → Vec) : Prop :=
  ∃ pair : D → Bool → L, ∀ (sel : D → Bool) (h : Vec),
    (∀ i, evalRow h (v (sel i) (pair i (sel i))) = 0) → h = 0

theorem wins_of_good (v : Bool → L → Vec) (p : Slot → L) (hg : good (chart v p)) :
    wins v := by
  obtain ⟨π, hg⟩ := hg
  refine ⟨fun i y => p (y, if y then π i else i), ?_⟩
  intro sel h hh
  by_contra hn
  apply hg sel
  apply Matrix.exists_mulVec_eq_zero_iff.mp
  refine ⟨h, hn, ?_⟩
  ext i
  change ∑ k, v (sel i) (p (sel i, if sel i then π i else i)) k * h k = 0
  simp_rw [mul_comm _ (h _)]
  exact hh i

theorem rule_pairing (round : Pattern → ℕ) (rule : Rule round) : Pairing := by
  classical
  intro L _ v tight
  change wins v
  by_contra fail
  have bad : ∀ p, ¬ good (chart v p) := fun p hg => fail (wins_of_good v p hg)
  choose p hp using fun y => extract (v y) (tight y)
  let P := {q : Slot → L // valid (chart v q)}
  have : Nonempty P := ⟨⟨fun i => p i.1 i.2, fun y => hp y⟩⟩
  apply frame_descent v tight (fun q : P => round (pat (chart v q.val)))
  intro q
  let c := chart v q.val
  obtain ⟨h,g,u,hu,old,step⟩ := rule c q.property (bad q.val)
  obtain ⟨H,hH⟩ := bracket_row c h
  obtain ⟨G,hG⟩ := bracket_row c g
  refine ⟨H,G,(u.1,q.val u), ?_, ?_, ?_⟩
  · rw [hH]
    exact hu.1
  · rw [hG]
    exact hu.2
  · rintro ⟨y,b⟩ hh hg ha
    rw [hH] at hh
    rw [hG] at hg
    simp only [hH,hG] at ha
    have hit : crosses c h g (v y b) := ⟨hh,hg⟩
    have no : ¬aligned c h g u y (v y b) := ha
    have fresh := exceptional_is_new c h g u old y _ hit no
    obtain ⟨k,hk,better⟩ := step y _ hit no (two_pivots q.property y _ fresh)
    let q' := Function.update q.val (y,k) b
    have eq : chart v q' = repl c y k (v y b) := chart_repl v q.val y k b
    have valid' : valid (chart v q') := eq.symm ▸ repl_valid q.property y k _ hk
    refine ⟨⟨q',valid'⟩, ?_⟩
    change round (pat (chart v q')) < round (pat c)
    rw [eq]
    exact better.resolve_left (by rw [← eq]; exact bad q')

theorem rule_simulation (round : Pattern → ℕ) (rule : Rule round) : Simulation :=
  pairing_iff_simulation.mp (rule_pairing round rule)

end
end Ququart.Local
#print axioms Ququart.Local.repl_valid
#print axioms Ququart.Local.extract
#print axioms Ququart.Local.two_pivots
#print axioms Ququart.Local.bracket_row
#print axioms Ququart.Local.bracket_smul
#print axioms Ququart.Local.exceptional_is_new
#print axioms Ququart.Local.chart_repl
#print axioms Ququart.Local.wins_of_good
#print axioms Ququart.Local.rule_pairing
#print axioms Ququart.Local.rule_simulation

