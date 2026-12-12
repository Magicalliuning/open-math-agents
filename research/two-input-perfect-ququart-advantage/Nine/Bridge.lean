import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.Ring

/-!
The analytic part of the proof. A signed second moment equal to zero
forces a crossing vector that fails the certified signed ratio.
The actual rank-four certificate is checked separately.
-/
namespace Ququart
open Matrix ComplexConjugate
open scoped Matrix MatrixOrder ComplexOrder
variable {I K : Type} [Fintype I] [Fintype K]

noncomputable def evalRow (h v : K → ℂ) := ∑ a, h a * v a

theorem signed_covariance (s : I → ℂ) (v : I → K → ℂ)
    (bal : ∀ a b, ∑ i, s i * v i a * conj (v i b) = 0) (h g : K → ℂ) :
    ∑ i, s i * evalRow h (v i) * conj (evalRow g (v i)) = 0 := by
  calc
    _ = ∑ i, ∑ a, ∑ b, h a * conj (g b) * (s i * v i a * conj (v i b)) := by
      apply Finset.sum_congr rfl
      intro i _
      unfold evalRow
      rw [Finset.mul_sum, Finset.sum_mul, map_sum]
      simp only [map_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b _
      apply Finset.sum_congr rfl
      intro a _
      ring
    _ = 0 := by
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero
      intro a _
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, bal, mul_zero, Finset.sum_const_zero]

theorem escape (s h g : I → ℂ) (u : I)
    (bal : ∑ i, s i * h i * conj (g i) = 0)
    (hs : s u ≠ 0) (hh : h u ≠ 0) (hg : g u ≠ 0) :
    ∃ i, h i ≠ 0 ∧ g i ≠ 0 ∧ s i * h i * g u ≠ s u * h u * g i := by
  classical
  by_contra! hall
  let C := Finset.univ.filter (fun i => h i ≠ 0 ∧ g i ≠ 0)
  have small : ∑ i ∈ C, s i * h i * conj (g i) = 0 := by
    rw [← bal]
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro i hi hni
    by_cases hx : h i = 0
    · simp [hx]
    by_cases hy : g i = 0
    · simp [hy]
    exact (hni (Finset.mem_filter.mpr ⟨hi, hx, hy⟩)).elim
  have pos : 0 < ∑ i ∈ C, Complex.normSq (g i) := by
    apply Finset.sum_pos' (fun i _ => Complex.normSq_nonneg _)
    exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hh, hg⟩, Complex.normSq_pos.mpr hg⟩
  have nz : (↑(∑ i ∈ C, Complex.normSq (g i)) : ℂ) ≠ 0 := by
    exact_mod_cast pos.ne'
  apply mul_ne_zero (mul_ne_zero hs hh) nz
  calc
    _ = ∑ i ∈ C, s i * h i * conj (g i) * g u := by
      rw [Complex.ofReal_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      obtain ⟨hhi, hgi⟩ := (Finset.mem_filter.mp hi).2
      rw [← Complex.mul_conj, ← mul_assoc, ← hall i hhi hgi]
      ring
    _ = 0 := by rw [← Finset.sum_mul, small, zero_mul]

/-- A certificate giving a strict decrease on every exceptional crossing
is incompatible with a nonempty family of actual basis pairs. -/
theorem descent {P : Type} [Nonempty P] (rank : P → ℕ) (s : I → ℂ) (v : I → K → ℂ)
    (bal : ∀ a b, ∑ i, s i * v i a * conj (v i b) = 0)
    (step : ∀ p, ∃ (h g : K → ℂ) (u : I), s u ≠ 0 ∧
      evalRow h (v u) ≠ 0 ∧ evalRow g (v u) ≠ 0 ∧
      ∀ i, evalRow h (v i) ≠ 0 → evalRow g (v i) ≠ 0 →
      s i * evalRow h (v i) * evalRow g (v u) ≠
        s u * evalRow h (v u) * evalRow g (v i) →
      ∃ q, rank q < rank p) : False := by
  classical
  have hex : ∃ n, ∃ p, rank p = n := ⟨_, Classical.arbitrary P, rfl⟩
  obtain ⟨p, hp⟩ := Nat.find_spec hex
  obtain ⟨h, g, u, hs, hh, hg, next⟩ := step p
  obtain ⟨i, hi, gi, hn⟩ := escape _ _ _ u (signed_covariance s v bal h g) hs hh hg
  obtain ⟨q, hq⟩ := next i hi gi hn
  rw [hp] at hq
  exact (Nat.not_lt_of_ge (Nat.find_min' hex ⟨q, rfl⟩)) hq

abbrev D := Fin 4
abbrev Mat := Matrix D D ℂ
/-- The quantifier over all finite frame pairs. The implication at the end
says that every transversal has zero annihilator. -/
def Pairing : Prop :=
  ∀ (L : Type) [Fintype L] (v : Bool → L → D → ℂ),
    (∀ y a b, ∑ i, v y i a * conj (v y i b) = (1 : Mat) a b) →
    ∃ pair : D → Bool → L, ∀ (sel : D → Bool) (h : D → ℂ),
      (∀ i, evalRow h (v (sel i) (pair i (sel i))) = 0) → h = 0

theorem factor (M : Mat) (h : M.PosSemidef) : ∃ A : Mat, M = A * Aᴴ := by
  obtain ⟨B, hb⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp h.nonneg
  exact ⟨Bᴴ, by rw [conjTranspose_conjTranspose, ← star_eq_conjTranspose, ← hb]⟩

theorem zero_factor (A V : Mat) (hz : trace ((A * Aᴴ) * (V * Vᴴ)) = 0) :
    Aᴴ * V = 0 := by
  apply trace_mul_conjTranspose_self_eq_zero_iff.mp
  rw [conjTranspose_mul, conjTranspose_conjTranspose]
  rw [mul_assoc A Aᴴ, trace_mul_comm A] at hz
  simpa only [mul_assoc] using hz

/-- From the frame statement to the promised game with general PSD effects. -/
theorem classical_of_pairing (hp : Pairing)
    {X B : Type} [Fintype B] (tested : X → Bool → Prop) (win : X → Bool → B → Prop)
    (ρ : X → Mat) (M : Bool → B → Mat)
    (hρ : ∀ x, (ρ x).PosSemidef) (ht : ∀ x, trace (ρ x) = 1)
    (hm : ∀ y b, (M y b).PosSemidef) (hs : ∀ y, ∑ b, M y b = 1)
    (hw : ∀ x y b, tested x y → ¬win x y b → trace (ρ x * M y b) = 0) :
    ∃ (enc : X → D) (dec : D → Bool → B), ∀ x y, tested x y → win x y (dec (enc x) y) := by
  classical
  choose V hV using fun y b => factor (M y b) (hm y b)
  let v : Bool → B × D → D → ℂ := fun y i a => V y i.1 a i.2
  have tight : ∀ y a b, ∑ i, v y i a * conj (v y i b) = (1 : Mat) a b := by
    intro y a b
    rw [← hs y, Matrix.sum_apply, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i _
    rw [hV, Matrix.mul_apply]
    rfl
  obtain ⟨pair, hpair⟩ := hp _ v tight
  let dec : D → Bool → B := fun i y => (pair i y).1
  have possible : ∀ x, ∃ i, ∀ y, tested x y → win x y (dec i y) := by
    intro x
    by_contra! hbad
    choose sel htest hfail using hbad
    obtain ⟨A, hA⟩ := factor _ (hρ x)
    have hzero : Aᴴ = 0 := by
      ext a b
      have hrow : (fun k => Aᴴ a k) = 0 := by
        apply hpair sel
        intro i
        have h := hw x (sel i) (dec i (sel i)) (htest i) (hfail i)
        rw [hA, hV] at h
        have hz := congrFun (congrFun (zero_factor A _ h) a) (pair i (sel i)).2
        rw [Matrix.mul_apply] at hz
        exact hz
      exact congrFun hrow b
    have hn := ht x
    simp [hA, hzero] at hn
  choose enc ok using possible
  exact ⟨enc, dec, ok⟩


/-- The literal all-games negative answer, with nonempty finite X and B. -/
def Simulation : Prop :=
  ∀ (X B : Type) [Fintype X] [Nonempty X] [Fintype B] [Nonempty B]
    (tested : X → Bool → Prop) (win : X → Bool → B → Prop),
    (∀ x y, tested x y → ∃ b, win x y b) →
    ∀ (ρ : X → Mat) (M : Bool → B → Mat),
    (∀ x, (ρ x).PosSemidef) → (∀ x, trace (ρ x) = 1) →
    (∀ y b, (M y b).PosSemidef) → (∀ y, ∑ b, M y b = 1) →
    (∀ x y b, tested x y → ¬win x y b → trace (ρ x * M y b) = 0) →
    ∃ (enc : X → D) (dec : D → Bool → B), ∀ x y, tested x y → win x y (dec (enc x) y)

theorem pure_of_row (h : D → ℂ) (hn : h ≠ 0) :
    ∃ ρ : Mat, ρ.PosSemidef ∧ trace ρ = 1 ∧
      ∀ w, evalRow h w = 0 → trace (ρ * vecMulVec w (star w)) = 0 := by
  let r := ∑ i, Complex.normSq (h i)
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hn
  have hr : 0 < r :=
    Finset.sum_pos' (fun i _ => Complex.normSq_nonneg _) ⟨j, Finset.mem_univ _, Complex.normSq_pos.mpr hj⟩
  have hm : (vecMulVec (star h) h).PosSemidef := by
    simpa using posSemidef_vecMulVec_self_star (star h)
  have ht : trace (vecMulVec (star h) h) = (r : ℂ) := by
    rw [trace_vecMulVec]
    unfold r dotProduct
    rw [Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_comm]
    exact Complex.mul_conj _
  refine ⟨r⁻¹ • vecMulVec (star h) h, hm.smul (inv_nonneg.mpr hr.le), ?_, ?_⟩
  · rw [trace_smul, ht, Complex.real_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ hr.ne',
        Complex.ofReal_one]
  · intro w hw
    change h ⬝ᵥ w = 0 at hw
    rw [Matrix.smul_mul, vecMulVec_mul_vecMulVec, hw]
    simp

theorem pairing_of_simulation (hsim : Simulation) : Pairing := by
  classical
  intro L hL v tight
  have hn : Nonempty L := by
    by_contra hempty
    have : IsEmpty L := not_nonempty_iff.mp hempty
    have hu := tight false 0 0
    simp at hu
  by_contra! fail
  choose sel h hx hne using fail
  choose ρ hρ ht hz using fun dec => pure_of_row (h dec) (hne dec)
  let X := D → Bool → L
  let M := fun (y : Bool) (b : L) => vecMulVec (v y b) (star (v y b))
  have hm : ∀ y b, (M y b).PosSemidef := fun y b => posSemidef_vecMulVec_self_star _
  have sum : ∀ y, ∑ b, M y b = 1 := by
    intro y
    ext i j
    rw [Matrix.sum_apply]
    exact tight y i j
  let win := fun (x : X) y b => trace (ρ x * M y b) ≠ 0
  have nonempty : ∀ (x : X) y, True → ∃ b, win x y b := by
    intro x y _
    by_contra! no
    have all : ∀ b, trace (ρ x * M y b) = 0 := fun b => not_not.mp (no b)
    have ht' := ht x
    rw [← mul_one (ρ x), ← sum y, Matrix.mul_sum, trace_sum] at ht'
    simp [all] at ht'
  obtain ⟨enc, dec, good⟩ := hsim X L (fun _ _ => True) win nonempty ρ M hρ ht hm sum
    (fun _ _ _ _ hbad => not_not.mp hbad)
  let i := enc dec
  exact good dec (sel dec i) trivial (hz dec _ (hx dec i))

theorem pairing_iff_simulation : Pairing ↔ Simulation := by
  refine ⟨?_, pairing_of_simulation⟩
  intro hp _ _ _ _ _ _ tested win _ ρ M hρ ht hm hs hw
  exact classical_of_pairing hp tested win ρ M hρ ht hm hs hw


def side {L : Type} (i : Bool × L) : ℂ := if i.1 then -1 else 1

/-- The signed covariance premise of descent follows from the two frame identities.
Zero columns and repeated rays are allowed here. -/
theorem frame_descent {L P : Type} [Fintype L] [Nonempty P]
    (v : Bool → L → D → ℂ)
    (tight : ∀ y a b, ∑ i, v y i a * conj (v y i b) = (1 : Mat) a b)
    (rank : P → ℕ)
    (step : ∀ p, ∃ (h g : D → ℂ) (u : Bool × L),
      evalRow h (v u.1 u.2) ≠ 0 ∧ evalRow g (v u.1 u.2) ≠ 0 ∧
      ∀ i : Bool × L, evalRow h (v i.1 i.2) ≠ 0 → evalRow g (v i.1 i.2) ≠ 0 →
      side i * evalRow h (v i.1 i.2) * evalRow g (v u.1 u.2) ≠
        side u * evalRow h (v u.1 u.2) * evalRow g (v i.1 i.2) →
      ∃ q, rank q < rank p) : False := by
  apply descent rank side (fun i : Bool × L => v i.1 i.2)
  · intro a b
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    simp [side, tight]
  · intro p
    obtain ⟨h,g,u,hh,hg,hstep⟩ := step p
    refine ⟨h, g, u, ?_, hh, hg, hstep⟩
    unfold side
    split <;> simp

end Ququart
#print axioms Ququart.signed_covariance
#print axioms Ququart.escape
#print axioms Ququart.descent
#print axioms Ququart.factor
#print axioms Ququart.zero_factor
#print axioms Ququart.classical_of_pairing
#print axioms Ququart.pure_of_row
#print axioms Ququart.pairing_of_simulation
#print axioms Ququart.pairing_iff_simulation
#print axioms Ququart.frame_descent

