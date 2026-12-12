import Bridge
import Mathlib.Tactic.FinCases

namespace Ququart

open Matrix ComplexConjugate
open scoped ComplexOrder Matrix

/-- Two independently indexed, possibly overcomplete frames. -/
theorem independent_labels (hp : Pairing) {L R : Type} [Fintype L] [Fintype R]
    (a : L → D → ℂ) (b : R → D → ℂ)
    (ha : ∀ i j, ∑ k, a k i * conj (a k j) = (1 : Mat) i j)
    (hb : ∀ i j, ∑ k, b k i * conj (b k j) = (1 : Mat) i j) :
    ∃ (s : D → L) (t : D → R), ∀ (sel : D → Bool) (h : D → ℂ),
      (∀ i, evalRow h (if sel i then b (t i) else a (s i)) = 0) → h = 0 := by
  have hL : Nonempty L := by
    by_contra h
    let _ := not_nonempty_iff.mp h
    simpa using ha 0 0
  have hR : Nonempty R := by
    by_contra h
    let _ := not_nonempty_iff.mp h
    simpa using hb 0 0
  obtain ⟨l⟩ := hL
  obtain ⟨r⟩ := hR
  let v : Bool → L ⊕ R → D → ℂ := fun y =>
    if y then Sum.elim (fun _ => 0) b else Sum.elim a (fun _ => 0)
  have tight : ∀ y i j, ∑ k, v y k i * conj (v y k j) = (1 : Mat) i j := by
    intro y i j
    cases y <;> simp [v,Fintype.sum_sum_type,ha,hb]
  obtain ⟨p,hp'⟩ := hp _ v tight
  refine ⟨fun i => Sum.elim id (fun _ => l) (p i false),
          fun i => Sum.elim (fun _ => r) id (p i true),?_⟩
  intro sel h hh
  apply hp' sel h
  intro i
  specialize hh i
  cases hy : sel i
  · rw [hy] at hh
    cases hi : p i false <;> simp [hi,v] at hh ⊢ <;> first | exact hh | simp [evalRow]
  · rw [hy] at hh
    cases hi : p i true <;> simp [hi,v] at hh ⊢ <;> first | exact hh | simp [evalRow]

def psdReal (M : Mat) :=
  M.IsHermitian ∧ ∀ z : D → ℂ, 0 ≤ (star z ⬝ᵥ (M *ᵥ z)).re

theorem real_iff (M : Mat) : psdReal M ↔ M.PosSemidef := by
  rw [posSemidef_iff_dotProduct_mulVec]
  constructor
  · rintro ⟨hh,hn⟩
    refine ⟨hh,fun z => Complex.nonneg_iff.mpr ⟨hn z,?_⟩⟩
    have he := star_dotProduct z (M *ᵥ z)
    rw [star_mulVec,hh.eq,← dotProduct_mulVec] at he
    have hm := congrArg Complex.im he
    rw [Complex.star_def,Complex.conj_im] at hm
    exact (eq_zero_of_neg_eq hm.symm).symm
  · exact fun h => ⟨h.1,fun z => (Complex.nonneg_iff.mp (h.2 z)).1⟩

def setting : Bool ≃ Fin 2 where
  toFun x := if x then 1 else 0
  invFun y := decide (y = 1)
  left_inv x := by cases x <;> rfl
  right_inv y := by fin_cases y <;> rfl

/-- Fin 2 settings, outputs first in the POVM, promises given by a predicate. -/
theorem two_settings (hp : Pairing) {X B : Type} [Fintype B]
    (P : X → Fin 2 → Prop) (A : X → Fin 2 → B → Prop)
    (ρ : X → Mat) (M : B → Fin 2 → Mat)
    (hρ : ∀ x, psdReal (ρ x) ∧ trace (ρ x) = 1)
    (hm : ∀ b y, psdReal (M b y)) (hs : ∀ y, ∑ b, M b y = 1)
    (hw : ∀ x y b, P x y → ¬ A x y b → trace (ρ x * M b y) = 0) :
    ∃ (enc : X → D) (dec : D → Fin 2 → B), ∀ x y, P x y → A x y (dec (enc x) y) := by
  obtain ⟨enc,dec,he⟩ := classical_of_pairing hp
    (fun x y => P x (setting y)) (fun x y => A x (setting y))
    ρ (fun y b => M b (setting y)) (fun x => (real_iff _).mp (hρ x).1) (fun x => (hρ x).2)
    (fun y b => (real_iff _).mp (hm b _)) (fun y => hs _)
    (fun x y b => hw x (setting y) b)
  refine ⟨enc,fun i y => dec i (setting.symm y),?_⟩
  intro x y
  simpa only [Equiv.apply_symm_apply] using he x (setting.symm y)

/-- The affirmative assertion in the question. -/
def advantage : Prop :=
  ∃ (X B : Type) (_ : Fintype X) (_ : Nonempty X) (_ : Fintype B) (_ : Nonempty B)
    (P : X → Bool → Prop) (A : X → Bool → B → Prop),
    (∀ x y, P x y → ∃ b, A x y b) ∧
    (∃ (ρ : X → Mat) (M : Bool → B → Mat),
      (∀ x, (ρ x).PosSemidef ∧ trace (ρ x) = 1) ∧
      (∀ y b, (M y b).PosSemidef) ∧ (∀ y, ∑ b, M y b = 1) ∧
      (∀ x y b, P x y → ¬A x y b → trace (ρ x * M y b) = 0)) ∧
    ¬ ∃ (enc : X → D) (dec : D → Bool → B), ∀ x y, P x y → A x y (dec (enc x) y)

theorem no_advantage_of_simulation (hs : Simulation) : ¬ advantage := by
  rintro ⟨X,B,fX,nX,fB,nB,P,A,hA,⟨ρ,M,hρ,hM,hI,hz⟩,no⟩
  exact no (@hs X B fX nX fB nB P A hA ρ M (fun x => (hρ x).1) (fun x => (hρ x).2) hM hI hz)

end Ququart
#print axioms Ququart.independent_labels
#print axioms Ququart.real_iff
#print axioms Ququart.two_settings
#print axioms Ququart.no_advantage_of_simulation
