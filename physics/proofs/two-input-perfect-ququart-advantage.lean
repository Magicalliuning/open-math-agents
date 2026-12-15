import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Lean

/-!
Four messages for two-setting perfect ququart games.
Self-contained research proof by Magicalliuning with OpenAI Codex (GPT-6 family).
For https://lefttosolve.com/physics/p/two-input-perfect-ququart-advantage

Check with Lean 4.33.1 and matching Mathlib, using lean -j2 -DElab.async=false.
Main result Ququart.no_advantage. Also see Ququart.universal_pairing and
Ququart.uniform_decoder. This file contains its own data and proof terms.
The Packing namespace only expands data into literals and Tree constructors.
Every tree is verified by decide +kernel. No external computation is trusted.
See the companion note for a proof outline and data format.
-/

/- Bridge -/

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


/- Local -/

/-!
A local determinant interface for the two-setting ququart question.
This file proves a conditional reduction. The finite certificate follows below.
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


/- Identities -/

/-!
Determinant identities over complex numbers supporting the local rule.
No inverse of a possibly singular chart is used.
-/
namespace Ququart.Local
open Matrix
noncomputable section

def rows4 (x y a b : Vec) : Mat := Matrix.of ![x,y,a,b]
def vol (x y a b : Vec) : ℂ := (rows4 x y a b).det

theorem swap_last (x y a b : Vec) : vol x y b a = -vol x y a b := by
  have e : rows4 x y b a = (rows4 x y a b).submatrix (Equiv.swap 2 3) id := by
    ext i j
    fin_cases i <;> rfl
  unfold vol
  rw [e, Matrix.det_permute, Equiv.Perm.sign_swap (by decide : (2 : D) ≠ 3)]
  simp

theorem replace2 (x y a b z : Vec) :
    ((rows4 x y a b).updateRow 2 z).det = vol x y z b := by
  unfold vol
  congr 1
  ext i j
  fin_cases i <;> rfl

theorem replace3 (x y a b z : Vec) :
    ((rows4 x y a b).updateRow 3 z).det = vol x y a z := by
  unfold vol
  congr 1
  ext i j
  fin_cases i <;> rfl

theorem cramer_rows (A : Mat) (w : Vec) :
    (∑ i, (A.updateRow i w).det • A i) = A.det • w := by
  have h := Aᵀ.mulVec_cramer w
  rw [det_transpose] at h
  rw [← h]
  ext k
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec,
    dotProduct, Matrix.transpose_apply, Matrix.cramer_transpose_apply]
  apply Finset.sum_congr rfl
  intro i _
  exact mul_comm _ _

/-- Laplace expansion against a second four-row matrix. -/
theorem transfer (A B : Mat) (w : Vec) (k : D) :
    A.det * (B.updateRow k w).det =
      ∑ i, (A.updateRow i w).det * (B.updateRow k (A i)).det := by
  rw [← Matrix.det_updateRow_smul, ← cramer_rows A w]
  rw [Fin.sum_univ_four, Fin.sum_univ_four]
  simp only [Matrix.det_updateRow_add, Matrix.det_updateRow_smul]

theorem plucker (x y a b c d : Vec) :
    vol x y a b * vol x y c d - vol x y a c * vol x y b d +
      vol x y a d * vol x y b c = 0 := by
  let A := rows4 x y a b
  let B := rows4 x y a d
  have ht := transfer A B c 2
  rw [Fin.sum_univ_four] at ht
  have h0 : (B.updateRow 2 (A 0)).det = 0 :=
    Matrix.det_updateRow_eq_zero (M := B) (i := 0) (by decide)
  have h1 : (B.updateRow 2 (A 1)).det = 0 :=
    Matrix.det_updateRow_eq_zero (M := B) (i := 1) (by decide)
  rw [h0,h1,mul_zero,mul_zero,zero_add,zero_add] at ht
  have ha : A 2 = a := rfl
  have hb : A 3 = b := rfl
  rw [ha,hb] at ht
  unfold A B at ht
  rw [replace2, replace2, replace2, replace3, replace2, swap_last x y b c] at ht
  change vol x y a b * vol x y c d = _ at ht
  rw [ht]
  ring

theorem swap_first (x y a b : Vec) : vol y x a b = -vol x y a b := by
  have e : rows4 y x a b = (rows4 x y a b).submatrix (Equiv.swap 0 1) id := by
    ext i j
    fin_cases i <;> rfl
  unfold vol
  rw [e, Matrix.det_permute, Equiv.Perm.sign_swap (by decide : (0 : D) ≠ 1)]
  simp

theorem swap_middle (x y a b : Vec) : vol x a y b = -vol x y a b := by
  have e : rows4 x a y b = (rows4 x y a b).submatrix (Equiv.swap 1 2) id := by
    ext i j
    fin_cases i <;> rfl
  unfold vol
  rw [e, Matrix.det_permute, Equiv.Perm.sign_swap (by decide : (1 : D) ≠ 2)]
  simp

end
end Ququart.Local

namespace Ququart.Algebra
open Ququart.Local

/-- The labels can be repeated. The interface works for any finite size. -/
structure Q (n : ℕ) where
  a : Fin n
  b : Fin n
  c : Fin n
  d : Fin n
  deriving DecidableEq

variable {n : ℕ}

def Q.mask (q : Q n) : ℕ :=
  2^q.a.val ||| 2^q.b.val ||| 2^q.c.val ||| 2^q.d.val

def Q.code (q : Q n) : ℕ :=
  q.a.val + n*(q.b.val + n*(q.c.val + n*q.d.val))

noncomputable def Q.val (v : Fin n → Vec) (q : Q n) :=
  vol (v q.a) (v q.b) (v q.c) (v q.d)

noncomputable def pm (s : Bool) (z : ℂ) : ℂ := if s then -z else z

theorem pm_neg (b : Bool) (x : ℂ) : pm (!b) (-x) = pm b x := by
  cases b <;> simp [pm]

theorem pm_mul (a b : Bool) (x y : ℂ) : pm a x * pm b y = pm (a ^^ b) (x*y) := by
  cases a <;> cases b <;> simp [pm]

abbrev OQ (n : ℕ) := Bool × Q n

def first (t : OQ n) : OQ n :=
  let q := t.2
  if q.a > q.b then (!t.1, ⟨q.b,q.a,q.c,q.d⟩) else t

def middle (t : OQ n) : OQ n :=
  let q := t.2
  if q.b > q.c then (!t.1, ⟨q.a,q.c,q.b,q.d⟩) else t

def last (t : OQ n) : OQ n :=
  let q := t.2
  if q.c > q.d then (!t.1, ⟨q.a,q.b,q.d,q.c⟩) else t

noncomputable def oval (v : Fin n → Vec) (t : OQ n) := pm t.1 (t.2.val v)

theorem oval_first (v : Fin n → Vec) (t : OQ n) : oval v (first t) = oval v t := by
  unfold first oval
  dsimp
  split
  · simp only [Q.val, swap_first (v t.2.a) (v t.2.b), pm_neg]
  · rfl

theorem oval_middle (v : Fin n → Vec) (t : OQ n) : oval v (middle t) = oval v t := by
  unfold middle oval
  dsimp
  split
  · simp only [Q.val, swap_middle (v t.2.a) (v t.2.b) (v t.2.c), pm_neg]
  · rfl

theorem oval_last (v : Fin n → Vec) (t : OQ n) : oval v (last t) = oval v t := by
  unfold last oval
  dsimp
  split
  · simp only [Q.val, swap_last (v t.2.a) (v t.2.b) (v t.2.c) (v t.2.d), pm_neg]
  · rfl

def normal (q : Q n) : OQ n := first (middle (last (first (middle (first (false,q))))))

theorem normal_eq (v : Fin n → Vec) (q : Q n) :
    pm (normal q).1 ((normal q).2.val v) = q.val v := by
  change oval v (normal q) = _
  unfold normal
  rw [oval_first, oval_middle, oval_last, oval_first, oval_middle, oval_first]
  rfl

noncomputable def prod (v : Fin n → Vec) (l : List (Q n)) := (l.map (Q.val v)).prod

theorem prod_append (v : Fin n → Vec) (l k : List (Q n)) :
    prod v (l ++ k) = prod v l * prod v k := by
  simp [prod]

def parity : List (Q n) → Bool
| [] => false
| a :: l => (normal a).1 ^^ parity l

def normalized (l : List (Q n)) := l.map (fun q => (normal q).2)

theorem eval_norm (v : Fin n → Vec) (l : List (Q n)) :
    prod v l = pm (parity l) (prod v (normalized l)) := by
  induction l with
  | nil => rfl
  | cons q l ih =>
    change (q.val v) * prod v l = _
    rw [← normal_eq v q, ih, pm_mul]
    rfl

def sorted (l : List (Q n)) :=
  List.insertionSort (fun a b : Q n => a.code ≤ b.code) (normalized l)

theorem eval_sorted (v : Fin n → Vec) (l : List (Q n)) :
    prod v l = pm (parity l) (prod v (sorted l)) := by
  have h : (sorted l).Perm (normalized l) := List.perm_insertionSort _ _
  rw [eval_norm v l]
  unfold prod
  rw [(h.map _).prod_eq]

/-- A binomial step uses the common labels x,y and the other four
labels a,b,c,d. The premise checks the left product and the vanished third term. -/
structure Step (n : ℕ) where
  x : Fin n
  y : Fin n
  a : Fin n
  b : Fin n
  c : Fin n
  d : Fin n

def Step.q (t : Step n) (a b : Fin n) : Q n := ⟨t.x,t.y,a,b⟩
def Step.left (t : Step n) := [t.q t.a t.b, t.q t.c t.d]
def Step.right (t : Step n) := [t.q t.a t.c, t.q t.b t.d]

def on (m : ℕ) (q : Q n) : Bool := m.testBit q.mask
def realizes (m : ℕ) (v : Fin n → Vec) : Prop :=
  ∀ q : Q n, on m q = true ↔ q.val v ≠ 0

def Step.ok (m : ℕ) (t : Step n) : Bool :=
  (on m (t.q t.a t.b) && on m (t.q t.c t.d)) &&
    !(on m (t.q t.a t.d) && on m (t.q t.b t.c))

theorem step_sound {v : Fin n → Vec} {m : ℕ} (hv : realizes m v) (t : Step n)
    (ok : t.ok m = true) :
    prod v t.left ≠ 0 ∧ prod v t.left = prod v t.right := by
  simp only [Step.ok, Bool.and_eq_true, Bool.not_eq_true'] at ok
  obtain ⟨⟨h₁,h₂⟩,h₃⟩ := ok
  have hz : (t.q t.a t.d).val v * (t.q t.b t.c).val v = 0 := by
    by_contra hn
    obtain ⟨hx,hy⟩ := mul_ne_zero_iff.mp hn
    rw [(hv _).mpr hx, (hv _).mpr hy] at h₃
    contradiction
  simp only [prod, Step.left, Step.right, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one]
  refine ⟨mul_ne_zero ((hv _).mp h₁) ((hv _).mp h₂), ?_⟩
  have h := plucker (v t.x) (v t.y) (v t.a) (v t.b) (v t.c) (v t.d)
  unfold Step.q Q.val at hz ⊢
  rw [hz, add_zero] at h
  exact sub_eq_zero.mp h

def lhs (l : List (Step n)) := l.flatMap Step.left
def rhs (l : List (Step n)) := l.flatMap Step.right

theorem steps_sound {v : Fin n → Vec} {m : ℕ} (hv : realizes m v) (l : List (Step n))
    (h : l.all (Step.ok m) = true) :
    prod v (lhs l) ≠ 0 ∧ prod v (lhs l) = prod v (rhs l) := by
  induction l with
  | nil => simp [lhs, rhs, prod]
  | cons t l ih =>
    rw [List.all_cons, Bool.and_eq_true] at h
    obtain ⟨ht,et⟩ := step_sound hv t h.1
    obtain ⟨hl,el⟩ := ih h.2
    change prod v (t.left ++ lhs l) ≠ 0 ∧ prod v (t.left ++ lhs l) = prod v (t.right ++ rhs l)
    rw [prod_append, prod_append]
    exact ⟨mul_ne_zero ht hl,by rw [et,el]⟩

def check (m : ℕ) (l : List (Step n)) (a b : List (Q n)) (negative : Bool) : Bool :=
  (l.all (Step.ok m)) &&
    decide (sorted (a ++ lhs l) = sorted (b ++ rhs l)) &&
    decide (parity (a ++ lhs l) = (negative ^^ parity (b ++ rhs l)))

theorem pm_xor (a b : Bool) (x : ℂ) : pm (a ^^ b) x = pm a (pm b x) := by
  cases a <;> cases b <;> simp [pm]

theorem check_sound {v : Fin n → Vec} {m : ℕ} (hv : realizes m v)
    (l : List (Step n)) (a b : List (Q n)) (s : Bool) (h : check m l a b s = true) :
    prod v a = pm s (prod v b) := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h,he⟩,hp⟩ := h
  obtain ⟨hn,hs⟩ := steps_sound hv _ h
  have heq : prod v (a ++ lhs l) = pm s (prod v (b ++ rhs l)) := by
    rw [eval_sorted v (a ++ lhs l), eval_sorted v (b ++ rhs l), he, hp, pm_xor]
  rw [prod_append, prod_append, ← hs] at heq
  apply mul_right_cancel₀ hn
  cases s <;> simpa [pm] using heq

theorem reject {v : Fin n → Vec} {m : ℕ} (l : List (Step n)) (h : check m l [] [] true = true) :
    ¬ realizes m v := by
  intro hv
  have he := check_sound hv l _ _ _ h
  change (1 : ℂ) = -1 at he
  norm_num at he
end Ququart.Algebra


/- Signed -/

/-!
Formal algebraic obligations for the 343 positive rounds and their
individual crossing extensions. This file does not assume realizability.
-/
namespace Ququart.Algebra
open Ququart.Local
variable {n : ℕ}
structure Ref (n : ℕ) where
  a : Fin n
  b : Fin n
  c : Fin n
  d : Fin n
  e : Fin n
  f : Fin n
  u : Fin n

def Ref.h (r : Ref n) (i : Fin n) : Q n := ⟨i,r.a,r.b,r.c⟩
def Ref.g (r : Ref n) (i : Fin n) : Q n := ⟨i,r.d,r.e,r.f⟩
def Ref.test (r : Ref n) (m : ℕ) (i : Fin n) := on m (r.h i) && on m (r.g i)
def Ref.hit (r : Ref n) (v : Fin n → Vec) (i : Fin n) :=
  (r.h i).val v ≠ 0 ∧ (r.g i).val v ≠ 0
def Ref.left (r : Ref n) (i : Fin n) := [r.h i, r.g r.u]
def Ref.right (r : Ref n) (i : Fin n) := [r.h r.u, r.g i]
def Ref.agree (r : Ref n) (v : Fin n → Vec) (i : Fin n) (y : Bool) :=
  sign y * (r.h i).val v * (r.g r.u).val v =
    sign (decide (r.u.val ≥ 4)) * (r.h r.u).val v * (r.g i).val v

theorem test_iff (r : Ref n) {m : ℕ} {v : Fin n → Vec} (hv : realizes m v) (i : Fin n) :
    r.test m i = true ↔ r.hit v i := by
  rw [Ref.test, Bool.and_eq_true, hv _, hv _]
  rfl

def proofOK (r : Ref n) (m : ℕ) (i : Fin n) (y : Bool) (l : List (Step n)) :=
  check m l (r.left i) (r.right i) (decide (r.u.val ≥ 4) ^^ y)

theorem ratio (r : Ref n) {m : ℕ} {v : Fin n → Vec} (hv : realizes m v)
    (i : Fin n) (y : Bool) (l : List (Step n)) (h : proofOK r m i y l = true) :
    r.agree v i y := by
  have z := check_sound hv l (r.left i) (r.right i) (decide (r.u.val ≥ 4) ^^ y) h
  simp only [Ref.left, Ref.right, prod, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one] at z
  unfold Ref.agree
  rw [mul_assoc, mul_assoc, z]
  cases decide (r.u.val ≥ 4) <;> cases y <;> simp [pm, sign]

structure Old where
  mask : ℕ
  ref : Ref 8
  traces : List (Fin 8 × List (Step 8))

def Old.ok (z : Old) : Bool :=
  z.ref.test z.mask z.ref.u && (List.finRange 8).all (fun i =>
    !z.ref.test z.mask i || i == z.ref.u ||
      z.traces.any (fun t => t.1 == i && proofOK z.ref z.mask i (decide (i.val ≥ 4)) t.2))
def Old.claim (z : Old) : Prop :=
  ∀ v : Fin 8 → Vec, realizes z.mask v →
    z.ref.hit v z.ref.u ∧ ∀ i, z.ref.hit v i → z.ref.agree v i (decide (i.val ≥ 4))

theorem Old.sound (z : Old) (ok : z.ok = true) : z.claim := by
  intro v hv
  rw [Old.ok, Bool.and_eq_true, List.all_eq_true] at ok
  refine ⟨(test_iff _ hv _).mp ok.1, ?_⟩
  intro i cross
  by_cases hi : i = z.ref.u
  · subst i
    rfl
  have hp := ok.2 i (List.mem_finRange i)
  simp only [(test_iff z.ref hv i).mpr cross, Bool.not_true, beq_iff_eq,
    Bool.or_eq_true, Bool.false_eq_true, false_or, hi, List.any_eq_true, Bool.and_eq_true] at hp
  obtain ⟨t, _, _, h⟩ := hp
  exact ratio _ hv _ _ _ h

structure Extra where
  mask : ℕ
  ref : Ref 9
  side : Bool
  trace : List (Step 9)
def Extra.ok (z : Extra) : Bool :=
  z.ref.test z.mask z.ref.u && z.ref.test z.mask 8 && proofOK z.ref z.mask 8 z.side z.trace
def Extra.claim (z : Extra) : Prop :=
  ∀ v : Fin 9 → Vec, realizes z.mask v →
    z.ref.hit v z.ref.u ∧ z.ref.hit v 8 ∧ z.ref.agree v 8 z.side
theorem Extra.sound (z : Extra) (ok : z.ok = true) : z.claim := by
  intro v hv
  simp only [Extra.ok, Bool.and_eq_true] at ok
  exact ⟨(test_iff _ hv _).mp ok.1.1,(test_iff _ hv _).mp ok.1.2,ratio _ hv _ _ _ ok.2⟩

structure Impossible where
  mask : ℕ
  trace : List (Step 9)
def Impossible.ok (z : Impossible) := check z.mask z.trace [] [] true
def Impossible.claim (z : Impossible) := ∀ v : Fin 9 → Vec, ¬ realizes z.mask v
theorem Impossible.sound (z : Impossible) (ok : z.ok = true) : z.claim :=
  fun _ => reject z.trace ok

end Ququart.Algebra

/- Support -/
namespace Ququart.Coverage
open Matrix Ququart.Local Ququart.Algebra
variable {n : ℕ}

def word (q : Q n) : D → Fin n := ![q.a,q.b,q.c,q.d]
def quad (f : D → Fin n) : Q n := ⟨f 0,f 1,f 2,f 3⟩

lemma word_quad (f : D → Fin n) : word (quad f) = f := by
  funext i
  fin_cases i <;> rfl

lemma mask_mem (q : Q n) (i : Fin n) :
    q.mask.testBit i.val = true ↔ i ∈ Set.range (word q) := by
  simp only [Q.mask, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq,
    Fin.val_inj, Set.mem_range]
  constructor
  · rintro (((h|h)|h)|h)
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
    · exact ⟨2,h⟩
    · exact ⟨3,h⟩
  · rintro ⟨j,rfl⟩
    fin_cases j <;> simp [word]

lemma val_word (v : Fin n → Vec) (q : Q n) :
    q.val v = (Matrix.of (v ∘ word q)).det := by
  unfold Q.val vol rows4
  congr 1
  ext i j
  fin_cases i <;> rfl

lemma det_depends (a b : D → Vec) (he : Set.range a = Set.range b) :
    (Matrix.of a).det ≠ 0 ↔ (Matrix.of b).det ≠ 0 := by
  rw [← isUnit_iff_ne_zero, ← isUnit_iff_ne_zero,
    ← Matrix.isUnit_iff_isUnit_det, ← Matrix.isUnit_iff_isUnit_det,
    ← Matrix.linearIndependent_rows_iff_isUnit, ← Matrix.linearIndependent_rows_iff_isUnit]
  change LinearIndependent ℂ a ↔ LinearIndependent ℂ b
  rw [linearIndependent_iff_card_eq_finrank_span, linearIndependent_iff_card_eq_finrank_span, he]

/-- An assignment of truth values to subset addresses. -/
def nz (v : Fin n → Vec) (m : ℕ) : Prop := ∃ q : Q n, q.mask = m ∧ q.val v ≠ 0

lemma nz_iff (v : Fin n → Vec) (q : Q n) : nz v q.mask ↔ q.val v ≠ 0 := by
  constructor
  · rintro ⟨r,he,hr⟩
    have hs : Set.range (word r) = Set.range (word q) := by
      ext i
      rw [← mask_mem, ← mask_mem, he]
    rw [val_word] at hr ⊢
    exact (det_depends _ _ (by rw [Set.range_comp,Set.range_comp,hs])).mp hr
  · exact fun h => ⟨q,rfl,h⟩

lemma nz_quad (v : Fin n → Vec) (f : D → Fin n) :
    nz v (quad f).mask ↔ (Matrix.of (v ∘ f)).det ≠ 0 := by
  rw [nz_iff, val_word, word_quad]

structure State where
  y : ℕ
  n : ℕ
def models (P : ℕ → Prop) (s : State) :=
  (∀ i, s.y.testBit i = true → P i) ∧ (∀ i, s.n.testBit i = true → ¬ P i)
def addY (s : State) (i : ℕ) : State := ⟨s.y ||| (2^i),s.n⟩
def addN (s : State) (i : ℕ) : State := ⟨s.y,s.n ||| (2^i)⟩

theorem split {P : ℕ → Prop} {s : State} (h : models P s) (i : ℕ) :
    models P (addY s i) ∨ models P (addN s i) := by
  by_cases hi : P i
  · left
    refine ⟨?_,h.2⟩
    intro j hj
    simp only [addY,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at hj
    rcases hj with hj | rfl
    · exact h.1 j hj
    · exact hi
  · right
    refine ⟨h.1,?_⟩
    intro j hj
    simp only [addN,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at hj
    rcases hj with hj | rfl
    · exact h.2 j hj
    · exact hi

inductive Tree where
  | leaf : ℕ → Tree
  | branch : ℕ → Tree → Tree → Tree
  | yes : ℕ → ℕ → Tree → Tree
  | no : ℕ → ℕ → Tree → Tree

def verify (test : State → ℕ → Bool) : Tree → State → Bool
  | .leaf token, s => test s token
  | .branch i a b, s => verify test a (addY s i) && verify test b (addN s i)
  | .yes i token a, s => test (addN s i) token && verify test a (addY s i)
  | .no i token a, s => test (addY s i) token && verify test a (addN s i)

theorem verify_sound (P : ℕ → Prop) (goal : Prop) (test : State → ℕ → Bool)
    (leaf : ∀ s t, models P s → test s t = true → goal)
    (tree : Tree) (s : State) (hs : models P s) (h : verify test tree s = true) : goal := by
  induction tree generalizing s with
  | leaf t => exact leaf s t hs h
  | branch i a b ia ib =>
    rw [verify, Bool.and_eq_true] at h
    exact (split hs i).elim (fun h' => ia _ h' h.1) (fun h' => ib _ h' h.2)
  | yes i t a ia =>
    rw [verify, Bool.and_eq_true] at h
    exact (split hs i).elim (fun h' => ia _ h' h.2) (fun h' => leaf _ t h' h.1)
  | no i t a ia =>
    rw [verify, Bool.and_eq_true] at h
    exact (split hs i).elim (fun h' => leaf _ t h' h.1) (fun h' => ia _ h' h.2)

def gpCheck (s : State) (t : Step n) : Bool :=
  s.y.testBit (t.q t.a t.b).mask && s.y.testBit (t.q t.c t.d).mask &&
  (s.n.testBit (t.q t.a t.c).mask || s.n.testBit (t.q t.b t.d).mask) &&
  (s.n.testBit (t.q t.a t.d).mask || s.n.testBit (t.q t.b t.c).mask)

lemma killed {v : Fin n → Vec} {s : State} (h : models (nz v) s) (a b : Q n)
    (hz : s.n.testBit a.mask = true ∨ s.n.testBit b.mask = true) : a.val v * b.val v = 0 := by
  apply mul_eq_zero.mpr
  rcases hz with hz|hz
  · exact Or.inl (not_not.mp (fun ha => h.2 _ hz ((nz_iff v a).mpr ha)))
  · exact Or.inr (not_not.mp (fun hb => h.2 _ hz ((nz_iff v b).mpr hb)))

theorem gp_sound {v : Fin n → Vec} {s : State} (h : models (nz v) s)
    (t : Step n) (ok : gpCheck s t = true) : False := by
  simp only [gpCheck,Bool.and_eq_true,Bool.or_eq_true] at ok
  have hb := killed h _ _ ok.1.2
  have hc := killed h _ _ ok.2
  have hn := mul_ne_zero ((nz_iff v (t.q t.a t.b)).mp (h.1 _ ok.1.1.1))
    ((nz_iff v (t.q t.c t.d)).mp (h.1 _ ok.1.1.2))
  have hp := plucker (v t.x) (v t.y) (v t.a) (v t.b) (v t.c) (v t.d)
  unfold Step.q Q.val at hb hc hn
  rw [hb,hc,sub_zero,add_zero] at hp
  exact hn hp

abbrev I := Fin 8
def pos (f : Bool) (i : D) : I :=
  if f then ⟨4+i.val,by omega⟩ else ⟨i.val, by omega⟩
def half (i : I) : Bool := decide (i.val ≥ 4)
def slot (i : I) : D := ⟨i.val % 4, Nat.mod_lt _ (by decide)⟩
theorem pos_slot (i : I) : pos (half i) (slot i) = i := by
  fin_cases i <;> rfl

def blockQ (f : Bool) := quad (pos f)
def exchange (f : Bool) (i j : D) := quad (Function.update (pos f) i (pos (!f) j))
def valid8 (v : I → Vec) := ∀ f, nz v (blockQ f).mask

def diagCheck (s : State) (f : Bool) (i : D) : Bool :=
  (List.finRange 4).all (fun j =>
    s.n.testBit (exchange f i j).mask || s.n.testBit (exchange (!f) j i).mask)

lemma update_mask (v : I → Vec) (f : Bool) (i j : D) :
    nz v (exchange f i j).mask ↔
    ((Matrix.of (v ∘ pos f)).updateRow i (v (pos (!f) j))).det ≠ 0 := by
  unfold exchange
  rw [nz_quad]
  have h : Matrix.of (v ∘ Function.update (pos f) i (pos (!f) j)) =
      (Matrix.of (v ∘ pos f)).updateRow i (v (pos (!f) j)) := by
    ext a b
    simp only [Matrix.of_apply,Function.comp_apply,Function.update_apply,
      Matrix.updateRow_apply,apply_ite v,ite_apply]
  rw [h]

theorem diag_sound {v : I → Vec} (hv : valid8 v) {s : State} (hs : models (nz v) s)
    (f : Bool) (i : D) (ok : diagCheck s f i = true) : False := by
  let A := Matrix.of (v ∘ pos (!f))
  let B := Matrix.of (v ∘ pos f)
  have he := transfer A B (B i) i
  rw [Matrix.updateRow_eq_self] at he
  have ha : A.det ≠ 0 := (nz_quad v _).mp (hv (!f))
  have hb : B.det ≠ 0 := (nz_quad v _).mp (hv f)
  apply mul_ne_zero ha hb
  rw [he]
  apply Finset.sum_eq_zero
  intro j _
  have ht := List.all_eq_true.mp ok j (List.mem_finRange j)
  rw [Bool.or_eq_true] at ht
  apply mul_eq_zero.mpr
  rcases ht with ht|ht
  · right
    by_contra hn
    exact hs.2 _ ht ((update_mask v f i j).mpr hn)
  · left
    by_contra hn
    apply hs.2 _ ht
    rw [update_mask,Bool.not_not]
    exact hn

def choices : List (D → Bool) :=
  (List.finRange 16).map fun x i => x.val.testBit i.val

lemma all_choices (r : D → Bool) : r ∈ choices := by
  have hh : ∀ a b c d : Bool, (![a,b,c,d] : D → Bool) ∈ choices := by
    decide +kernel
  have he : r = ![r 0,r 1,r 2,r 3] := by funext i; fin_cases i <;> rfl
  rw [he]
  exact hh _ _ _ _

def transversal (π : D → D) (sel : D → Bool) (i : D) : I :=
  if sel i then pos true (π i) else pos false i

def successful (v : I → Vec) :=
  ∃ π : D → D, ∀ sel : D → Bool, nz v (quad (transversal π sel)).mask

def cutCheck (s : State) (π : D → D) : Bool :=
  choices.all fun sel => s.y.testBit (quad (transversal π sel)).mask

theorem cut_sound {v : I → Vec} {s : State} (h : models (nz v) s)
    (π : D → D) (ok : cutCheck s π = true) : successful v :=
  ⟨π,fun sel => h.1 _ (List.all_eq_true.mp ok _ (all_choices sel))⟩

def ren (g : I → I) (q : Q 8) : Q 8 := ⟨g q.a,g q.b,g q.c,g q.d⟩

lemma nz_ren (v : I → Vec) (g : I → I) (q : Q 8) :
    nz (v ∘ g) q.mask ↔ nz v (ren g q).mask := by
  rw [nz_iff,nz_iff]
  rfl

open scoped Classical in
noncomputable def key (v : I → Vec) : List (Q 8) → ℕ
| [] => 0
| q :: qs => (if nz v q.mask then 2^qs.length else 0) + key v qs

lemma key_bound (v : I → Vec) (xs : List (Q 8)) : key v xs < 2^xs.length := by
  induction xs with
  | nil => simp [key]
  | cons q qs ih =>
    rw [key,List.length_cons,pow_succ]
    split <;> omega

def compareBits (s : State) (g : I → I) : List (Q 8) → Bool
| [] => false
| q :: qs =>
  let a := q.mask
  let b := (ren g q).mask
  if a == b || (s.y.testBit a && s.y.testBit b) || (s.n.testBit a && s.n.testBit b)
  then compareBits s g qs
  else s.y.testBit a && s.n.testBit b

lemma compare_sound {v : I → Vec} {s : State} (h : models (nz v) s)
    (g : I → I) (l : List (Q 8)) (ok : compareBits s g l = true) :
    key (v ∘ g) l < key v l := by
  classical
  induction l with
  | nil => simp [compareBits] at ok
  | cons q qs ih =>
    rw [key,key]
    simp only [compareBits] at ok
    split at ok
    · rename_i he
      have same : nz (v ∘ g) q.mask ↔ nz v q.mask := by
        rw [nz_ren]
        simp only [Bool.or_eq_true,beq_iff_eq,Bool.and_eq_true] at he
        rcases he with (he | ⟨a,b⟩) | ⟨a,b⟩
        · rw [he]
        · exact iff_of_true (h.1 _ b) (h.1 _ a)
        · exact iff_of_false (h.2 _ b) (h.2 _ a)
      simp only [same]
      exact Nat.add_lt_add_left (ih ok) _
    · rw [Bool.and_eq_true] at ok
      have hx := ok
      have hz : ¬ nz (v ∘ g) q.mask := mt (nz_ren _ _ _).mp (h.2 _ hx.2)
      rw [if_neg hz,if_pos (h.1 _ hx.1),zero_add]
      exact Nat.lt_of_lt_of_le (key_bound _ _) (Nat.le_add_right _ _)

def digit (a i : ℕ) : D := ⟨(a >>> (2*i)) % 4, Nat.mod_lt _ (by decide)⟩
def perm (a : ℕ) (i : I) : I :=
  pos (a.testBit 16 ^^ half i) (digit a i.val)

def blockPerm (g : I → I) (f : Bool) : Prop :=
  Function.Bijective g ∧ ∀ i, half (g i) = (f ^^ half i)

def permOK (a : ℕ) : Bool := (List.finRange 8).all (fun i =>
  (List.finRange 8).any (fun j => perm a j == i))

theorem perm_sound (a : ℕ) (h : permOK a = true) : blockPerm (perm a) (a.testBit 16) := by
  constructor
  · apply Finite.surjective_iff_bijective.mp
    intro i
    obtain ⟨j,_,he⟩ := List.any_eq_true.mp (List.all_eq_true.mp h i (List.mem_finRange i))
    exact ⟨j,beq_iff_eq.mp he⟩
  · have hp : ∀ (b : Bool) (i : D), half (pos b i) = b := by decide +kernel
    intro i
    exact hp _ _

def canonical (v : I → Vec) (l : List (Q 8)) : Prop :=
  ∀ g f, blockPerm g f → key v l ≤ key (v ∘ g) l

def univ (l : List (Q 8)) := l.foldr (fun q m => (2^q.mask) ||| m) (0 : ℕ)

lemma univ_mem (l : List (Q 8)) (i : ℕ) :
    (univ l).testBit i = true ↔ ∃ q ∈ l, q.mask = i := by
  induction l with
  | nil => simp [univ]
  | cons q qs ih =>
    change ((2^q.mask) ||| univ qs).testBit i = true ↔ _
    simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq,ih]
    simp

def distinctQ (q : Q 8) := q.a != q.b && q.a != q.c && q.a != q.d &&
  q.b != q.c && q.b != q.d && q.c != q.d

lemma nz_distinct (v : I → Vec) (q : Q 8) (h : nz v q.mask) : distinctQ q = true := by
  rw [nz_iff, val_word,← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det,
    ← Matrix.linearIndependent_rows_iff_isUnit] at h
  have inj : Function.Injective (word q) := Function.Injective.of_comp
    (show Function.Injective (v ∘ word q) from h.injective)
  have hn : ∀ i j, i ≠ j → word q i ≠ word q j := fun _ _ h => mt (@inj _ _) h
  simp only [distinctQ, Bool.and_eq_true, bne_iff_ne]
  exact ⟨⟨⟨⟨⟨hn 0 1 (by decide),hn 0 2 (by decide)⟩,hn 0 3 (by decide)⟩,
    hn 1 2 (by decide)⟩,hn 1 3 (by decide)⟩,hn 2 3 (by decide)⟩

def spansAll (l : List (Q 8)) :=
  ∀ a b c d : I, distinctQ ⟨a,b,c,d⟩ = true → (univ l).testBit (Q.mask (n:=8) ⟨a,b,c,d⟩) = true

def targetCheck (qs : List (Q 8)) (s : State) (g : I → I) (m : ℕ) :=
  ((m &&& univ qs) == m) && qs.all (fun q =>
    if m.testBit q.mask then s.y.testBit (ren g q).mask else s.n.testBit (ren g q).mask)

theorem target_sound {v : I → Vec} {s : State} (h : models (nz v) s)
    {l : List (Q 8)} (hl : spansAll l) (g : I → I) (m : ℕ)
    (ok : targetCheck l s g m = true) : realizes m (v ∘ g) := by
  rw [targetCheck,Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at ok
  intro q
  rw [← nz_iff]
  unfold on
  by_cases hq : (univ l).testBit q.mask = true
  · obtain ⟨w,hw,he⟩ := (univ_mem l _).mp hq
    rw [← he,nz_ren]
    have hr := ok.2 w hw
    split at hr
    · rename_i ha
      exact iff_of_true ha (h.1 _ hr)
    · rename_i ha
      exact iff_of_false ha (h.2 _ hr)
  · apply iff_of_false
    · intro hy
      rw [← ok.1,Nat.testBit_and,Bool.and_eq_true] at hy
      exact hq hy.2
    · intro hy
      exact hq (hl _ _ _ _ (nz_distinct _ _ hy))

end Ququart.Coverage

namespace Ququart.Coverage
open Ququart.Algebra Ququart.Local

def read3 (x : ℕ) (j : ℕ) : I := ⟨(x >>> (3*j)) % 8,Nat.mod_lt _ (by decide)⟩
def gp8 (x : ℕ) : Step 8 :=
  ⟨read3 x 0,read3 x 1,read3 x 2,read3 x 3,read3 x 4,read3 x 5⟩

def leaf8 (qs l : List (Q 8)) (targets : List ℕ) (s : State) (token : ℕ) : Bool :=
  let p := token >>> 3
  let k := token % 8
  if k = 0 then gpCheck s (gp8 p)
  else if k = 1 then diagCheck s (p.testBit 2) (digit p 0)
  else if k = 2 then cutCheck s (fun i => digit p i.val)
  else if k = 3 then permOK p && compareBits s (perm p) l
  else permOK p && (targets[p >>> 17]?).any (targetCheck qs s (perm p))

def accounted (targets : List ℕ) (v : I → Vec) :=
  ∃ g f, blockPerm g f ∧ ∃ m ∈ targets, realizes m (v ∘ g)

theorem leaf8_sound {qs l : List (Q 8)} {targets : List ℕ} {v : I → Vec} (hq : spansAll qs)
    (hv : valid8 v) (bad : ¬successful v) (hmin : canonical v l) (s : State) (t : ℕ)
    (hs : models (nz v) s) (ok : leaf8 qs l targets s t = true) : accounted targets v := by
  unfold leaf8 at ok
  dsimp only at ok
  split at ok
  · exact (gp_sound hs _ ok).elim
  split at ok
  · exact (diag_sound hv hs _ _ ok).elim
  split at ok
  · exact (bad (cut_sound hs _ ok)).elim
  split at ok
  · rw [Bool.and_eq_true] at ok
    exact (Nat.not_lt_of_ge (hmin _ _ (perm_sound _ ok.1)) (compare_sound hs _ _ ok.2)).elim
  rw [Bool.and_eq_true] at ok
  have hp := perm_sound _ ok.1
  have tt := ok.2
  cases h : targets[(t >>> 3) >>> 17]? with
  | none => simp [h] at tt
  | some m =>
    rw [h] at tt
    exact ⟨_,_,hp,m,List.mem_of_getElem? h, target_sound hs hq _ _ tt⟩

def initial8 : State := ⟨2^(blockQ false).mask ||| 2^(blockQ true).mask, 0⟩

theorem initial8_models {v : I → Vec} (h : valid8 v) : models (nz v) initial8 := by
  simp only [models,initial8,Nat.testBit_or,Nat.testBit_two_pow,
    Bool.or_eq_true,decide_eq_true_eq]
  constructor
  · rintro i (rfl|rfl)
    · exact h false
    · exact h true
  · simp

theorem certify8 {qs l : List (Q 8)} {targets : List ℕ} {tree : Tree}
    (hq : spansAll qs) (h : verify (leaf8 qs l targets) tree initial8 = true) :
    ∀ v : I → Vec, valid8 v → ¬successful v → canonical v l → accounted targets v := by
  intro v hv bad hmin
  exact verify_sound (nz v) _ _ (leaf8_sound hq hv bad hmin) _ _ (initial8_models hv) h

end Ququart.Coverage


/- Relabel -/
namespace Ququart.Coverage
open Ququart.Local Ququart.Algebra Matrix
noncomputable section

def decode : I ≃ Slot where
  toFun i := (half i, slot i)
  invFun j := pos j.1 j.2
  left_inv := pos_slot
  right_inv := by
    rintro ⟨b,i⟩
    cases b <;> fin_cases i <;> rfl

def orientation (p : I ≃ Slot) (f : Bool) := ∀ i, (p i).1 = (f ^^ half i)
lemma half_pos (b : Bool) (i : D) : half (pos b i) = b := by
  cases b <;> fin_cases i <;> rfl

lemma orientation_comp {p : I ≃ Slot} {f b : Bool} (hp : orientation p f)
    {g : I → I} (hg : blockPerm g b) :
    orientation ((Equiv.ofBijective g hg.1).trans p) (f ^^ b) := by
  intro i
  change (p (g i)).1 = _
  rw [hp,hg.2,Bool.xor_assoc]

theorem minimal_label (c : Chart) (l : List (Q 8)) :
    ∃ p f, orientation p f ∧ canonical (c ∘ p) l := by
  classical
  have h : ∃ k, ∃ p f, orientation p f ∧ key (c ∘ p) l = k := by
    exact ⟨_,decode,false,fun i => by rw [Bool.false_xor]; rfl,rfl⟩
  obtain ⟨p,f,hp,he⟩ := Nat.find_spec h
  refine ⟨p,f,hp,?_⟩
  intro g b hg
  rw [he]
  exact Nat.find_min' h ⟨_,_,orientation_comp hp hg,rfl⟩

lemma pos_injective (b : Bool) : Function.Injective (pos b) := by
  intro i j h
  have he : ∀ x, slot (pos b x) = x := by
    intro x
    cases b <;> fin_cases x <;> rfl
  rw [← he i,← he j,h]

lemma snd_injective (g : D → Slot) (b : Bool)
    (hb : ∀ i, (g i).1 = b) (hi : Function.Injective g) :
    Function.Bijective (fun i => (g i).2) := by
  apply Finite.injective_iff_bijective.mp
  intro i j h
  exact hi (Prod.ext ((hb i).trans (hb j).symm) h)

lemma valid_labels {c : Chart} (hc : valid c) {p : I ≃ Slot} {f : Bool}
    (hp : orientation p f) : valid8 (c ∘ p) := by
  intro b
  rw [blockQ,nz_quad]
  let g := p ∘ pos b
  have hb : ∀ i, (g i).1 = (f ^^ b) := by
    intro i
    change (p (pos b i)).1 = _
    rw [hp, half_pos]
  have he := snd_injective g _ hb (p.injective.comp (pos_injective b))
  have eq : Set.range ((c ∘ p) ∘ pos b) = Set.range (fun i => c (f ^^ b,i)) := by
    ext v
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨(g i).2, congrArg c (Prod.ext (hb i).symm rfl)⟩
    · rintro ⟨j,rfl⟩
      obtain ⟨i,hi⟩ := he.2 j
      exact ⟨i,congrArg c (Prod.ext (hb i) hi)⟩
  exact (det_depends _ _ eq).mpr (hc _)

/-- Reorient any ordered family of transversal pairs into the usual
permutation between the two original blocks. -/
lemma recover_good (c : Chart) (u : Bool → D → Slot)
    (hu : ∀ b i, (u b i).1 = b) (hi : ∀ b, Function.Injective (u b))
    (ht : ∀ sel : D → Bool, (Matrix.of (fun i => c (u (sel i) i))).det ≠ 0) :
    good c := by
  let e (b : Bool) := Equiv.ofBijective _ (snd_injective (u b) b (hu b) (hi b))
  let π := (e false).symm.trans (e true)
  refine ⟨π,?_⟩
  intro sel
  let g := fun i => c (sel i, if sel i then π i else i)
  let t := fun i => c (u (sel (e false i)) i)
  have eq : ∀ i, t i = g (e false i) := by
    intro i
    unfold t g
    apply congrArg c
    refine Prod.ext (hu _ _) ?_
    change (u (sel (e false i)) i).2 = if sel (e false i) then π (e false i) else e false i
    cases sel (e false i)
    · rfl
    · change e true i = e true ((e false).symm (e false i))
      rw [Equiv.symm_apply_apply]
  apply (det_depends t g _).mp (ht (fun i => sel (e false i)))
  ext v
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨e false i,(eq i).symm⟩
  · rintro ⟨j,rfl⟩
    obtain ⟨i,rfl⟩ := (e false).surjective j
    exact ⟨i,eq i⟩

theorem good_labels {c : Chart} {p : I ≃ Slot} {f : Bool} (hp : orientation p f)
    (hs : successful (c ∘ p)) : good c := by
  obtain ⟨π,success⟩ := hs
  have hi : Function.Injective π := by
    intro i j he
    by_contra hn
    have h := (nz_quad _ _).mp (success (fun _ => true))
    apply h
    apply Matrix.det_zero_of_row_eq hn
    change c (p (pos true (π i))) = c (p (pos true (π j)))
    rw [he]
  let u : Bool → D → Slot := fun b i => p (if f ^^ b then pos true (π i) else pos false i)
  apply recover_good c u
  · intro b i
    unfold u
    rw [hp]
    cases f <;> cases b <;> simp [half_pos]
  · intro b
    by_cases hb : (f ^^ b) = true
    · simpa only [u,hb,if_true,Function.comp_def] using p.injective.comp ((pos_injective true).comp hi)
    · simpa only [u,if_neg hb,Function.comp_def] using p.injective.comp (pos_injective false)
  · intro sel
    have hh := success (fun i => f ^^ sel i)
    rw [nz_quad] at hh
    exact hh

/-- The only extra input here is the root certificate for lexicographically
minimal labelings. -/
theorem coverage_transfer {targets : List ℕ} {l : List (Q 8)}
    (cert : ∀ v, valid8 v → ¬successful v → canonical v l → accounted targets v)
    (c : Chart) (hc : valid c) (hb : ¬good c) :
    ∃ p f, orientation p f ∧ ∃ m ∈ targets, realizes m (c ∘ p) := by
  obtain ⟨p,f,hp,hmin⟩ := minimal_label c l
  obtain ⟨g,b,hg,m,hm,hr⟩ := cert _ (valid_labels hc hp) (mt (good_labels hp) hb) hmin
  exact ⟨_,_,orientation_comp hp hg,m,hm,hr⟩
end
end Ququart.Coverage


/- Unpack -/
/- Pure proof-data expansion at elaboration time. The only possible tree
expressions have four constructors and literal natural numbers. The kernel
still has to check the predicates on these trees, and on every table. -/
namespace Ququart.Packing
open Lean Elab Term
open Ququart.Coverage
set_option maxRecDepth 20000
set_option maxHeartbeats 10000000

def digit64 (c : Char) : Nat :=
  let u := c.toNat
  if 65 ≤ u && u ≤ 90 then u-65 else if 97 ≤ u && u ≤ 122 then u-71
  else if 48 ≤ u && u ≤ 57 then u+4 else if u == 45 then 62 else 63

abbrev Input := Array Nat × Nat
abbrev Decoder := StateM Input

def one : Decoder Nat := fun (a,i) => (a[i]!,a,i+1)
def fixed (n : Nat) : Decoder Nat := do
  let mut v := 0
  for i in [:n] do v := v ||| ((← one) <<< (i*6))
  return v

def variableNat : Decoder Nat := do
  let mut v := 0
  for i in [:10] do
    let d ← one
    v := v ||| ((d%32) <<< (5*i))
    if d < 32 then break
  return v

def decode {α} (p : Decoder α) (s : String) : α :=
  (p (s.toList.toArray.map digit64,0)).1

def indices (k n : Nat) := (List.range n).filter fun i => k.testBit i
def four : Array Nat := ((List.range 512).filter fun k => (indices k 9).length == 4).toArray
def sparse (m : Nat) : Nat := Id.run do
  let mut v := 0
  for i in [:four.size] do
    if m.testBit i then v := v ||| (1 <<< four[i]!)
  return v

def tuple (n k b : Nat) : String :=
  "⟨" ++ String.intercalate "," ((List.range k).map fun i =>
    toString ((n >>> (b*i)) % (1 <<< b))) ++ "⟩"

def arrayText (n : Nat) (p : Decoder String) : Decoder String := do
  let mut a := #[]
  for _ in [:n] do a := a.push (← p)
  return "[" ++ String.intercalate "," a.toList ++ "]"

def traceText : Decoder String := do
  arrayText (← one) (do return tuple (← fixed 4) 6 4)

def recordText (k : Nat) : Decoder String := do
  let m := toString (sparse (← fixed (if k < 2 then 12 else 21)))
  if k == 0 then return "(" ++ m ++ ", " ++ (← traceText) ++ ")"
  if k == 2 then return "⟨" ++ m ++ ", " ++ (← traceText) ++ "⟩"
  let r ← fixed 4
  let head := "⟨" ++ m ++ ", " ++ tuple r 7 3 ++ ", "
  if k == 1 then
    let v ← arrayText (← one) (do
      return "(" ++ toString (← one) ++ ", " ++ (← traceText) ++ ")")
    return head ++ v ++ "⟩"
  return head ++ toString (r.testBit 21) ++ ", " ++ (← traceText) ++ "⟩"

def recordsText (k : Nat) : Decoder String := do
  let mut a := #[]
  let size := (← get).1.size
  for _ in [:size] do
    if (← get).2 ≥ size then break
    a := a.push (← recordText k)
  return "[" ++ String.intercalate "," a.toList ++ "]"

elab "records " k:num s:str : term <= expected => do
  let t := decode (recordsText k.getNat) s.getString
  match Parser.runParserCategory (← getEnv) `term t with
  | .error msg => throwError "{msg}"
  | .ok stx => elabTerm stx expected

def leafE (t : Nat) := mkApp (mkConst ``Tree.leaf) (mkRawNatLit t)
def branchE (i : Nat) (a b : Expr) := mkApp3 (mkConst ``Tree.branch) (mkRawNatLit i) a b
def stepE (b : Bool) (i t : Nat) (a : Expr) :=
  mkApp3 (mkConst (if b then ``Tree.yes else ``Tree.no)) (mkRawNatLit i) (mkRawNatLit t) a

partial def read8 : Decoder Expr := do
  let x ← variableNat
  let i := (x >>> 2) % 256
  if x%4 == 0 then return leafE (x >>> 2)
  if x%4 == 1 then return branchE i (← read8) (← read8)
  return stepE (x%4 == 2) i (x >>> 10) (← read8)

elab "eTree " s:str : term => return decode read8 s.getString

structure Product where
  old : Nat
  bit : Nat
  token : Nat
  deriving Inhabited

def groups : Array (Array Product) := Id.run do
  let mut out := #[]
  for p in [:256] do
    let xy := indices p 8
    if xy.length != 2 then continue
    for t in [:256] do
      if (p &&& t) != 0 then continue
      let tri := indices t 8
      if tri.length != 3 then continue
      let mut a := #[]
      for i in tri do
        let rest := t ^^^ (1 <<< i)
        let cd := indices rest 8
        let u := xy[0]! + 16*xy[1]! + 256*i + 32768 + 65536*cd[0]! + 1048576*cd[1]!
        a := a.push (Product.mk (p+rest) (1 <<< (p+(1 <<< i))) (u*8))
      out := out.push a
  return out

abbrev Rules := Array (Nat × Array Product)
def active (m : Nat) : Rules := Id.run do
  let mut a : Rules := #[]
  for group in groups do
    let mut r := 0
    for t in group do
      if m.testBit t.old then r := r ||| t.bit
    if r != 0 then a := a.push (r,group)
  return a.qsort fun i j => i.1 < j.1

def single (a : Nat) := a != 0 && (a &&& (a-1)) == 0

def witness (g : Array Product) (a : Nat) : Nat := Id.run do
  for t in g do
    if a == t.bit then return t.token
  return 0

abbrev Force := Bool × Nat × Nat
def wrap (ops : List Force) (e : Expr) :=
  ops.foldl (fun a t => stepE t.1 t.2.1 t.2.2 a) e

/-- A denotes one ordered pass through the three-term relations involving
the new vector. Duplicate masks have the same inference. All witnesses
are checked by gpCheck and no soundness property of this expander is used. -/
partial def visit9 (rules : Rules) (y n : Nat) : Decoder Expr := do
  let c ← one
  if c == 1 then return leafE (← variableNat)
  if c == 0 then
    let mut yes := y
    let mut no := n
    let mut ops : List Force := []
    for (r,g) in rules do
      let a := r ^^^ (r &&& no)
      if single a then
        let t := witness g a
        if a &&& yes != 0 then return wrap ops (leafE t)
        ops := (false,256+a.log2,t) :: ops
        no := no ||| a
      else
        let z := a &&& yes
        let b := a ^^^ z
        if single z && single b then
          ops := (true,256+b.log2,witness g z) :: ops
          yes := yes ||| b
    return wrap ops (← visit9 rules yes no)
  let ix ← if c < 4 then one else pure (c-4)
  let i := four[70+ix]!
  let d := 1 <<< (i-256)
  if c == 2 then return stepE true i (← variableNat) (← visit9 rules (y ||| d) n)
  if c == 3 then return stepE false i (← variableNat) (← visit9 rules y (n ||| d))
  return branchE i (← visit9 rules (y ||| d) n) (← visit9 rules y (n ||| d))

def read9 : Decoder Expr := do
  let rules := active (sparse (← fixed 12))
  let i ← one
  let j ← one
  visit9 rules ((1 <<< (four[70+i]!-256)) ||| (1 <<< (four[70+j]!-256))) 0

elab "nTree " s:str : term => return decode read9 s.getString
end Ququart.Packing

/- Cycles -/
namespace Ququart.Algebra
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
/-- Sparse basis masks with proofs in the form of signed binomial products. -/
def data : List (ℕ × List (Step 8)) := records 0 "VD3Rhxuf_-aPIwEkUwECdwElJxAkcxAGJxASRyAnFDB1F98ueN35rqX8PIAF2VBBlJBBXZSFkdiFFdlB0F1BGJ2FUJJHtF_6V9t2TPIQIjVQI3UwElYwEyVQFnNhA2NxAXJyAlFZHrN-m1_d3PPJQIjVQI3UwElYwEyVQFnNhA2NxAXJyAFFyAkFZHvN_-1__-XPLgE3YwEyZwFmQBNXZxBjRDF1ZUFnJ0BmM0FTJlJHN2ByUZHvN_-1_93fPIQIjVQI3UwElYwEyVQFnNhA2NxAXJyAlFNHu3_8d_1_vPIwEkYwEFJwEyRxACZxAkcxAXJyAlFDB2FNHv3_-d_93TPIQIjVQI3UwElYwEyVQFnNhA2NxAXJyAlFdHt__699t2fPJQIjVQI3UwElYwEyVQFnNhA2NxAUJxAHJyAlFdHv_-_99_39LIQIjRQI3QwEkYwEyRAFnNhA2NxAHJyAkFdHv__-9_93fPIQIjVQI3UwElYwEyVQFnNhA2NxAXJyAlF9-f_3_7-f_7LNQIWRgEjVwEnUxAyZBBXJhB0JxBGVyAXYSBhRiF0VzBlQ0FSN2F1I9-f__77_393LPQITdgE2cgElRAF2IwFjYBBzJBBnJBJldxByQCB1EyFkNzBhQ1BWQ2BTJ2FCV9-b__77_3_3LPQI3QgE1QgEzRwECVwEidwEmUAFXZhATRyAXQCB1YCB2NDBSZjB1RUBhJkBnM9-b__77_393LMQI2VgEjdwIXZQFGNQNHZwFSZyAXUyA1ZSF0YzBWFzFWJUBhJ9-f__97uv93LIQI1QQIjRQI2NgEXNwECVwE0JwEmQAFlN9-f_397vv93LNQI2VgEjVwEnUwI1ZQFyNgJXNxAyZyAXYSBWQSFHZyBhVlBhc2F1I9-f_397uv93LIQI1QQIjRQI2NgEXNwECVwE0JwEmQAFlN9-ff397uv93LIQI1QQIjRQI2NgEXNwECVwE0JwEmQAFlN9-bf397uv93LIQI1QQIjRQI2NgEXNwECVwE0JwEmQAFlN9-f___7uv93LKQFnYhMWdxBDZxBUNyEldSBhdzBVQzFWJ1B2Q2FCV9-f_3_7vv93LIQI2NgEXNwEmUwEyVhAlNyARZyAXUTB2J9-f_3_7uv93LIQI2NgEXNwEmUwEyVhAlNyARZyAXUTB2J9-ff3_7_v93LIQI1QQInNQIzRhAWNxACVxAkJxAnQBB1N9-ff3_7vv93LIQI1QQInNQIzRhAWNxACVxAkJxAnQBB1N9-ff3_7uv93LIQI1QQInNQIzRhAWNxACVxAkJxAnQBB1N9-bf3_7_v_3LLhMFdxAnQxAyZBJ1NhJDdSF0cSFHZUFjckFyV1BjJ1B2Q9-bf3_7_v93LIQI1QQInNQIzRhAWNxACVxAkJxAnQBB1N9-bf3_7vv93LIQI1QQInNQIzRhAWNxACVxAkJxAnQBB1N9-bf3_7uv93LIQI1QQInNQIzRhAWNxACVxAkJxAnQBB1N9-f_3_7v_93LIQI2NgEXNwEmUwEyVhAlNyARZyAXUTB2J9-f_3_7u_93LIQI2NgEXNwEmUwEyVhAlNyARZyAXUTB2J9-ff3_7u_93LIQInNgE2QgEzRwEHJxAkJyABZyAXQCB2N9-b_3_7v__3LIgEXNgE2QgEzRhAlNyABZyAUFyAXQCB2N9-b_3_7v_93LIgEXNgE2QgEzRhAlNyABZyAUFyAXQCB2N9-b_3_7u__3LIgEXNgE2QgEzRhAlNyABZyAUFyAXQCB2N9-b_3_7u_93LIgEXNgE2QgEzRhAlNyABZyAUFyAXQCB2N9-bf3_7u__3LIgEXNgE2QgEzRhAlNyABZyAUFyAXQCB2N9-bf3_7u_93LIQInNgE2QgEzRwEHJxAkJyABZyAXQCB2N9-f_3_7v_9_LIQI2NgEXNwEmUwEyVhAlNyARZyAXUTB2J9-f_3_7u_9_LIQI2NgEXNwEmUwEyVhAlNyARZyAXUTB2J9-ff3_7u_9_LIQI2NgEXNwEmUwEyVhAlNyARZyAXUTB2J9-bf__7-___LIwEHJwEmUwEyVxAkJyARZyAFFyAXUTB2J9-bf__7-_9_LIwEHJwEmUwEyVxAkJyARZyAFFyAXUTB2J9-bf__7u_9_LIwEHJwEmUwEyVxAkJyARZyAFFyAXUTB2J9-bf3_7u_9_LIQI2NgEXNwEmUwEyVhAlNyARZyAXUTB2J98ueN3_7uf9PMQITRQI2QgE1QgEjRwECZAF2NxAkUBBXNyABVyAWQCBlNDByF98ueN3_b-b_PIgE1QgEjRgE2NhAXNyABVyA0FyAWQCBlNVHt7_6v_v3PPLQI2cQIjVgE2UwEkYwEyZgFXJxAFJyAWFyAhRiBXMjB0JdHv__v_9-_9OKwE0ZAFnNBB2UxBDZTFGdzBkVzFWR0FlNlF0c1FDZdHv__v_9-_8OKwE0ZAFnNBB2UxBDZTFGdzBkVzFWR0FlNlF0c1FDZ9-f--6_d_9-PHQQ2VhMUZBBjJBB3URBGdRB0NRJjd9-f--8_uv9-PIQI1QQIjRQI2NgEXNwECVwE0JwEmQAFlN9-b__9___9vNJQITRgE1QgEjVwEkUAFWNgFCdCB1YiBXRkBzJ9-f__9_u_93LIQI1QQIjRQI2NgEXNwECVwE0JwEmQAFlN9-f_39_u_93LIQI1QQIjRQI2NgEXNwECVwE0JwEmQAFlN9-b__9_u__3LKwE0VwEHZQNkdiF0NiFHVTB2RjBFJjBXJUJnN1BkJ9-b__9_u_93LIQI1QQIjRQI2NgEXNwECVwE0JwEmQAFlN9-b_39_u__3LKwE0VwEHZQNkdiF0NiFHVTB2RjBFJjBXJUJnN1BkJ9-b_39_u_93LIQI1QQIjRQI2NgEXNwECVwE0JwEmQAFlN9-ff39_u_93LIQI1QQIjRQI2NgEXNwECVwE0JwEmQAFlN9-bf39_u__3LIQITRQI2QwEkUwEiRAFWNhAlNxAGJyAUF9-bf39_u_93LIQI1QQIjRQI2NgEXNwECVwE0JwEmQAFlN9-f__9_u_9_LIQI1QQIjRQI2NgEXNwECVwE0JwEmQAFlN9-ff_9_u_9_LIQI1QQIjRQI2NgEXNwECVwE0JwEmQAFlN9-bf_9_u_9_LIQI1QQIjRQI2NgEXNwECVwE0JwEmQAFlN9-f_39_u_9_LIQI1QQIjRQI2NgEXNwECVwE0JwEmQAFlN9-ff39_u_9_LIQI1QQIjRQI2NgEXNwECVwE0JwEmQAFlN9-bf39_____LIQITRQI2QwEkUwEiRAFWNhAlNxAGJyAUF9-bf39___9_LIQITRQI2QwEkUwEiRAFWNhAlNxAGJyAUF9-bf39_v_9_LIQITRQI2QwEkUwEiRAFWNhAlNxAGJyAUF9-bf39_-___LIQITRQI2QwEkUwEiRAFWNhAlNxAGJyAUF9-bf39_-_9_LIQITRQI2QwEkUwEiRAFWNhAlNxAGJyAUF9-bf39_u_9_LIQI1QQIjRQI2NgEXNwECVwE0JwEmQAFlN9-f__9_Ob9_NIQI1QQIjRQI2NgEXNwECVwE0JwEmQAFlN9-ff_9_Ob9_NIQI1QQIjRQI2NgEXNwECVwE0JwEmQAFlN9-f__9_u_9_PIQI1QQIjRQI2NgEXNwECVwE0JwEmQAFlN9-f_39_u_9_PIQI1QQIjRQI2NgEXNwECVwE0JwEmQAFlN9-ff39_u_9_PIQI1QQIjRQI2NgEXNwECVwE0JwEmQAFlN9-bf39_____PIQITRQI2QwEkUwEiRAFWNhAlNxAGJyAUF9-bf39___9_PIQITRQI2QwEkUwEiRAFWNhAlNxAGJyAUF9-bf39_v_9_PIQITRQI2QwEkUwEiRAFWNhAlNxAGJyAUF9-bf39_u_9_PIQI1QQIjRQI2NgEXNwECVwE0JwEmQAFlN9-_f7__e_93LQQI2NgE1QgEWdgEjRgEjRgE3QwEmUwE0ZhATRCBnVSBxYSBUYSBxRiBHNDBWIjB1J9-7f7__e__3LKgEWdgEjRwEnUwE0ZyAUFSBxNiBHNDBWITBnJjB1J9-7f7__e_93LLQI2NgEWdgEjRgE3QwE0ZgFjcyAUFyAFdCBnNSBxNDBWI9-7f7__e_9_LKgEldwEmUwEyVwEHZgFycyAFFyAUZSBXMDBhJTB2J9_7f7__e_93PLQI2NgEWdgEjRgE3QwE0ZgFjcyAUFyAFdCBnNSBxNDBWI"

theorem distinct : data.length = 88 ∧ (data.map Prod.fst).Nodup := by
  decide +kernel

theorem checked : data.all (fun t => check t.1 t.2 [] [] true) = true := by
  decide +kernel

theorem excluded (m : ℕ) (hm : m ∈ data.map Prod.fst) (v : Fin 8 → Ququart.Local.Vec) :
    ¬ realizes m v := by
  obtain ⟨⟨m,l⟩, h, rfl⟩ := List.mem_map.mp hm
  exact reject l (List.all_eq_true.mp checked _ h)

end Ququart.Algebra

/- OldData -/
namespace Ququart.Algebra
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
def oldCases0 : List Old := records 1 "ZF3xQxwo4OmKQDZGAZF3xQx0s6v3OpX8ABDDyBGN1BhN2BlMZD3xgx0c-vXLYFZCAVHNru7q9tM_N0X1ACBJwFCZwJ2UxBUZSBnFyBTY1BxY1BmM1FiN2FlMDDhBkMiBRNkBXMZF3xQx2s__3OsX8ACBB0BlEDCAJzVDBlcVD3Rhxuf_-bPzX7ADBCwEidxAmcEHwQldxAWdyA1RTBhQTBHJTF0JjBUcFLwEkUwECdwElcwEidxAkcxAlYxAGJxASRyARdDB1FTBXYVD3Rhxuf__bPhP6ABDCQIzRxAkcVD3Rhxuf__aPRDaGBHByAnFVHNKOqu_rNuJQDZFAVHPru_u__M_NQHrBAVHNru7u_vN_N0X1ACBFgE2cwECdAFjdhBkciBXFDGQIjRgE2UAFjdxAkYyARZDBXYNHOnvte_zFzOaFRGANHOnvte_3N_NjHjBBCCxACdyAUcNHPnv_e_7FzORGaFAdHOvvt-73N_NgHjBBCCQIzRgE3QdHLvv3-7bE7OaERGAdHPvv_-__E7OsesACBCAFjVBB2UCCQJjRSB2QdHv_-_-__M_NsesACBCAFjVBB2UCCQJjRSB2Q98ueN_5rqX8PRDaEAVHv7_vp67_aPsfsACBCAFzVBB3UCEQIzRAFzVhA3QCF3UVHv7_vp67_6PsfsACBCAFzVBB3UCBUB3IVHv7_vp67_ePsfsACBCAFzVBB3UCEQIzRAFzVhA3QCF3UJHtF_7V9t2TPIDRHAJHtF_7V9t2zPIDRHAJHtF_6V9t2zPIDRHAZHrN-m1_f_vOZFRGBHDQIjVQI3URBnNZHrN-m1_f3PPiXjABBCgEzRhA3QZHrN-m1_f3vPRDRGBHBhAnNZHrN-m1_d3vPiXjABBCgEzRhA3QZHvN-v1_9_PPsfsACBCUB3IUFzJCCAJzVCB3UZHvN-v1_93PPZFrCCEKQIjVQI3UwElYwESRwEyVQFnNhA2NxAlQxAXJyAkFGHQIjVQI3UwEyVQFnNhA2NxAlYxAXJZHvN__1__-3OsesACBBUB2ECCAJjVCB2UZHvN_-1__-3OIDRHAZHvN__1__-XPoWjBAZHvN__1__-3PjFRGAZHvN_-1__-3PIDRHAZHvN__1_9_XPoGZCAZHvN_-1_9_XPQDZFAZHvN__1_93fPoGRDANHv3_vd_9_9NaFRGBHDgEjVgE3USBnNNHv3_vd_9__NRDZFBHBxAXJNHv3_-d__2TPRDRGBHBhAnNNHv3_-d__2zPRDRGBHBhAnNNHu3_9d_1_vNZFjCBGGwEyRxACZxAkcxAlYxAXJDB2FNHu3_8d_13zPRDRGBHBhAnNNHv3_-d_93zPRDRGBHBhAnNNHu3_9d_1__NqOaAANHu3_8d_1__PzPaABFEwE1ZxAXJyAWcjBlc"
theorem oldCases0_ok : oldCases0.all Old.ok = true := by decide +kernel
def oldCases1 : List Old := records 1 "dHt_-799t-_NZERGAdHv_-_9__-7NsesACBCAFjVBB2UCBUB2IdHv_-_9__-9NsesACBCAFjVBB2UCBUB2IdHv_-_9__-_NjFRGAdHt__799t2fPRDRGBHBhAnNdHt_-799t2fPhOjABCCQIjRhA2QdHt__799t2_PIDRHAdHt__699t2_PhOjABCCQIjRhA2QdHv__-9__2fPoGRDAdHu_-99_1_7NwHRDAdHv_-_9_9_7NwHRDA9-f__77_39vNIWjFA9-b__77_39vNRGsDA9-f___7_39vNIWjFA9-b___7_3_vNjGZCA9-b___7_39vNqe0ABBQyQ2VSB2NSF0YSF0YSFDdSFDdyBlRDBnVjF0JzBGVzFGJzFkVUJ2NlFnQ2B1E2BSR9-f___7__9vNIDRGBHBQInN9-b___7___vNjGZCA9-b___7__9vNjGZCA9-f___7-f_7LQDZEBHBwEHJ9-f_3_7_f_7LZWrACEOQI2QQIzRgETRgE3QwEmUwEyVhAlNxAnQBB2NyARZyAxRyAXUCBXNTB2JHFwEmUwEyVxAnYyARZTB2J9-ff3_7_393LIWsDA9-bf3_7_3_3LaMjABHJwEiVwEnUxAGJxAyRyAVYyAUFyAXQyAxVTBnJ9-bf3_7_393LRDRFBGBhAWN9-f___7u_93LQNjGA9-b___7u__3LaEjBBGJwEHJwEiRwEmUwEyVyAUYyARZyAFFyAXUTB2J9-b___7u_93LaEjBBGHQInNgE2QgEzRwEHJwEiRyAXQCB2N9-b___7u__7LaEjBBGJwEHJwEiRwEmUwEyVyAUYyARZyAFFyAXUTB2J9-b_3_7v__7LRDRFBGBhAWN9-b_3_7u__7LiWjACBCgEjRhA2QHQQIjRQI3QgE1NgEjRwE0JwEmQwEiVwEnUAF3YhAWNhA2QyAVYyAxRyAxVTBnJkBXI9-f___7u_9_LQNjGA9-ff__7-_9_LZEjCBFJwECVwE0JwEiVwEnUxAkUxAGJyAVYyAxVTBnJ9-ff__7u_9_LZEjCBFHgMHZiBHNDFyZTB0FzBhUzBlJzBWQ9-ff__7_39_NIDRGBHBQInN9-bf__7_39_NRDZEBGBxAGJ9-ff__7-_9_NIWjFA9-bf__7-___NRDaEBFByAFF9-bf__7-_9_NQDZEBHBwEHJ9-f___7u_9_PQNjGA9-f_3_7v_9_PIWrEA9-f_3_7u_9_PQDZEBHBwEHJ9-ff3_7u_9_PIDRGBHBQInN9-bf3_7u_9_PIDRGBHBQInNZF3xQx3v__3OsPaABGGwESRwEmQxAlJyAUUDBmUUB3YZF3xQx3v_v3OQDZGBHBwEnJZFPMKu3r9PmKQDZHAZFPNr-3v_u3OsesACBBUB2ECCAJjVCB2UZFPNr-3v_v3OsW0ACBCgFSRhBlQDCAJjVDBlY"
theorem oldCases1_ok : oldCases1.all Old.ok = true := by decide +kernel
def oldCases2 : List Old := records 1 "ZFPNr-3r_v_OpGaEAZFPNr-3r9n_PsWjABBGgEjRwESRAJjVhA2QxAlQBJ2UZDPNn_3f_u3PsWjACBDDBlEUB3EUB2FHFAJjVAJ3UCB2NDBlYUB3YZDPNn_3f-vXLQDZFBHBwEXJJHNFv7X9tmzPIDRHAZHLNv337YmfLiOrAAZHPNv_3_4uXLsW0ACBBkBlEDCAJjVDBlYZHPNv_3_4mfLsesACBBUB2ECCAJjVCB2UZHLNv337bu_ORDaECFByAFFHByAHFZHLNv337bm_PiWjABBCgEjRhA2QZHPNv_3__u3OsesACBCQFjRRB2QCCAJjVCB2UZHPNv_3__u3PsesACBDDBXFUB2F0B1ECCAJjVCB2UZHPNv_3__u_OsesACBEgEjRAJjVhA2QBJ2UCCAJjVCB2UZHPNv_3__m_PsesACBBUB2ECCAJjVCB2UZHLNv33_enfLQDZFBHBwEXJNHOnvtf_1v_NRDZFBHBxAXJNHPnv_f__mzPRDRGBHBhAnNdHPvv___4mfLRGRDAdHLvv3_7bm_PRDRGBHBhAnNdHPvv____m_PRDRGBHBhAnN98ueN__42arPZERFA98ueN__Y2arPhNjABCCQITRhA1Q98ueN3_9-brPRDZEBHBxAHJ98ueN3_d-brP1XsACBIgF0VBJ2UhBHVyEUZCFlNSBGNTFCZlBkMDFgQnVCBWdSNkdyBFZlBnM98ueN3__uf9PZEjCBHLQITRQI2QgE1QgEjRwECZAF2NxAkUBBXNyABVyAWQCBlN98ueN3_f-f9PQGZEBHCwEHZgJ0N98ueN3_b-f9PQGZEBHDQI2cQIjRgFHJ98ueN3_f-b_P1XsACBCSBGFlBnEDCSBHN1BmM98ueN___uf9NjHZCA98ueN__7uf9NRDaEBHByAHF98ueN___uf9PjHZCA98ueN__7uf9PRDaEBHByAHFRHuJ_9n-261PIDRHARHuJ_8n-261PIDRHAZHrN-m3_e3vPQDZFBHBwEXJZHvN-v37-_mOsfsACBEgEzRAJzVhA3QBJ3UCCAJzVCB3UZHvN-v3_-_vOYFZCAZHvN-v3_-7vOpGaEAZHvN_-3_4y2JsWjACBFgFSRhMUZhBlQCB2USFjRHJgEjRgE2NgE3QAJjVAJ3UyAWRyA1RDBlYUB3YZHvN__3_4-3LsWjACBEwESRxA1RxAnQUB2EHFAJjVAJ3UCB2NDBlYUB3YZHvN__3__-3OpWjAAZHvN_-3__-3OsesACBBUB2ECCAJjVCB2UZHvN__3__-3PsWjACBCDBlEUB2EHFAJjVAJ3UCB2NDBlYUB3YZHvN_-3__-3PiesABBEgEjRwElQhA2QxASRZHvN__3_-_3OpGaEAZHvN_-3_-_3OpGZCAZHvN__3_-7_OYFZCAZHvN__37-7_OQesBA"
theorem oldCases2_ok : oldCases2.all Old.ok = true := by decide +kernel
def oldCases3 : List Old := records 1 "ZHvN_-3_-7_OZFRGBHDQIjVQI3URBnNZHvN_-37-7_OaFrBBEJQI2cQIjVwESRwE1JhA2UhBXJyAlRyA0ZiBTcVHv7_vv_-z0NIDRHAVHv7_vv9_z0NQGRDAVHv7_vv9-z0NsfsACBCAFzVBB3UCCQJzRSB3QVHv7_vv9_71PQOjFAVHv7_vv9771PZEaFBGDwECVwEkYDBWFVHv7_vv9-71PQDRGBHBgEnNVHv7_vv_-_7NZERGBHDQIjRQI3QBBnNVHv7_vv_-__NqGRDAVHv7_vv9-__NaFRGBHDgEjVgE3USBnNVHv7_vv_7_bPZERGBHDQIjRQI3QBBnNVHv7_vv_7_fPQGZFBHCwEXZgJ1NVHv7_vv_73fPRDRGBHBhAnNVHv7_vv97_fPYFRGBHDQIjVQI3UQFnNVHv7_vv973fPRDRGBHBhAnNVHt7_7v9o2_LQDZFBHBwEXJVHv7__v__y0NQDRGBHBgEnNVHv7_-v__61PQDRGBHBgEnNVHt7_7v9t2_PRDRGBHBhAnNVHt7_6v9t-_PhOjABCCQIjRhA2QVHt7_6v9t2_PROjAAVHv7_-v__-bPsesACBCAFjVBB2UCBUB2IVHv7_-v__-fPQGZFBHCwEXZgJ1NVHv7_-v__2fPRDRGBHBhAnNVHt7_7v_u_vNqGaBAVHt7_7v_v3PPZEaGBHCyAnRDF2JVHt7_7v_r3PPrWzADBCwESZxAlYELgJ3QwFlRxIUZxIFdDF2JDJ2VjBFFjFHJ1BUY1FjR2BhMHPgFUNwJlNwJWRhBFJhJ0chJFdyAlRSNkdiFDdDBWJTBnYUBjJUB2J2B0I2F1IVHt7_7v_u3vPZEaGBHCyAnRDF2JVHt7_6v_u3vPjOjABCCwECZyAWQVHv7__v_-z0NoGyBBDCQIjVwElYVHv7__v9_z0NsHyBBDEAFnNiBTQkBxI0BTUVHv7__v9-z0NQGZFAVHv7_-v9_71OQGZFAVHv7_-v9-71OQGZFAVHv7_-v9_71PQOaFAVHv7_-v9-71PQGZFAVHt7_7v_u__NqGaBAVHt7_7v_v3fPRGaFAVHt7_7v_r3fPQP0DAVHt7_6v_v3fPhGyDBHIQI2UgEjVgF1JhA2QxACZxAUJhBnQyAlFVHt7_7v_u3_PhHaGAVHt7_6v_u3_PRGaFAdHv__v_79_7NIDRHAdHv__v_9_7_OIDRHAdHv__v_977_OsfsACBCAFzVBB3UCCAJzVCB3UdHv__v_9-7_OYFRGAdHv__-__4y2JsesACBCAFjVBB2UCCUB3IUB2J"
theorem oldCases3_ok : oldCases3.all Old.ok = true := by decide +kernel
def oldCases4 : List Old := records 1 "dHt__7_9o2_LIDRHAdHt_-7_9o2_LROjAAdHv_-___467LIDRHAdHv______y2NsesACBCAFjVBB2UCEQIjRgE2QAFjVCB2UdHv_-____-7NsesACBCAFjVBB2UCBUB2IdHv_-____-_NaFRGBHCgEnVSBnNdHt__7_9t2_PIDRHAdHt__6_9t2_PhOjABCCQIjRhA2QdHv__-___6_O0HRDAdHu__9_937_OZFRGBHDQIjVQI3URBnNdHu__9_9z7_OQDRGBHBgEnNdHu__8_937_OZFRGBHDQIjVQI3URBnNdHu_-9_937_OQDRGBHBgEnNdHu_-9_9z7_OQDRGBHBgEnNdHv__-_9_7_OQDRGBHBgEnNdHv__-_9-7_OpGRDA9-f--6_f_8-PIDRGBHBQInN9-f--8_v_--OpesABCDRB2JUB3I1BBJ9-f---_v_-8OQNjGA9-f---_v_--OjFRGA9-f---_Pb9-JiVjABBCgETRhA1Q9-f---_Nb9-JRDZEBHBxAHJ9-f---_t__8OpG0CBDDCBjVDBmUlFyQ9-f__v_Ob9_NQNjGA9-f__v_-7ffPQDZEBHBwEHJ9-f_3v__7ffPRFjHA9-f_3v_-7ffPQDZEBHBwEHJ9-f____4_8vNIDRGBHBQInN9-f__9___9vNIDRGBHBQInN9-b__9____vNgFaBBHKQITRgE2cgE1QgEjVwEkUAFWNAFldCB1YiBXRkBzJ9-f_____39vNIWjFA9-b_____3_vNjGRFA9-b_____39vNqe0ABBFgEjdwEmchByciB1FjBHF9-f______9vNIDRGBHBQInN9-b_______vNjGRFA9-b______9vNIDRGBHBQInN9-f____-f_7LQDZEBHBwEHJ9-f_3___f_7LiFZGA9-f_3__-f_7LQDZEBHBwEHJ9-f_39_v_93LQDRFBHBgEXN9-b_39_v__3LIDRGBHJgEjRgE3QwEmUwEyVyAUYyARZyAFdCBnNTB2J9-b_39_v_93LQDRFBHBgEXN9-ff_9_e_93LQDZEBHBwEHJ9-bf_9_e__3LRFaEA9-bf_9_e_93LZHZCCEPQITRQI2QQInNgE2cgEjRwEkUwEHJwEiRAFWNhA1NhA2QxAkdhBjcyAUFiBHFGOQITRQI2QQInNgE2cgEjRwEkUwEHJwEiRAFWNhA1NhA2QhBjcyAUFiBHF9-b__9_u__7LQDRFBHBgEXN9-b_39_v__7LQDRFBHBgEXN9-b_39_u__7LQDRFBHBgEXN"
theorem oldCases4_ok : oldCases4.all Old.ok = true := by decide +kernel
def oldCases5 : List Old := records 1 "9-ff_9_-_9_LIDRGBHBQInN9-b__9_u_3_LQDRFBHBgEXN9-bf_9_-___LQDZEBHBwEHJ9-bf_9_-_3_LQDZEBHBwEHJ9-bf_9_-_9_LIDRGBHBQInN9-bf_9_u_3_LQDRFBHBgEXN9-f_39_v_9_LRFRDBHHQInNwEiVwEnUhAWNyAVYSBxcTBnJ9-f_39_r_9_LQFjBBGFQI1QQIjRgE2UwECVAFlN9-ff39___9_LRFjHA9-ff39_v_9_LIDRGBHBQInN9-ff39_7_9_LgNaHA9-ff39_r_9_LaEaBBFNQITRQI2QQInNgE1NwEkUwEiRwEiVwEnUAFWNxAGJyAVYyA0VTBnJ9-ff39_-_9_LZEjCBFHQITRQI2QwEiRAFWNhAlNxAkUxAGJ9-f_3__PbV7MYPqEA9-f_3__ObV7MQDZEBHBwEHJ9-f____Ob9_NgGZCBHFQI2NQI3QgEjRwEmQAF3Y9-ff___Ob9_NgGZCBHFQI2NQI3QgEjRwEmQAF3Y9-b__7__3f_NIXjGA9-b__7___f9NZGsCA9-b__7___f_NIWjHA9-b__7_-_f_NQDZEBHBwEHJ9-f_3__b_V7MhGqDA9-bf3__f_3_MRDRFCGBhAWNHBhAXN9-bf3__e_3_MRDRFCGBhAWNHBhAXN9-ff_9_-_9_NQDZEBHBwEHJ9-bf_9_-___NQDZEBHBwEHJ9-bf_9_-_9_NQDZEBHBwEHJ9-f____739_NIDRGBHBQInN9-ff___739_NIDRGBHBQInN9-f_39_v_9_PIDRGBHBQInN9-ff39___9_PIDRGBHBQInN9-ff39_v_9_PIDRGBHBQInN9-b__9_u_f_PQDZEBHBwEHJ9-b_39_v_f_PQDRFBHBgEXN9-b_39_u_f_PQDRFBHBgEXNZF_96_3v_-_OZFRGBHDQIjVQI3URBnNZF_96_3v_u_OZFRGBHChAnVRJnNZF_9a_3v_-_PaEZFBHCwEXRDBXJZF_9a_3v_u_PQDZGBHBwEnJZF_9a_3v_2_PRDRGBHBhAnNZF_9a_3v_m_PRDRGBHBhAnNZF_97_3v__3OwHRDAZF_97_3v_v3OpW0ABDEgF3IhB1NiBHNjBhcZH_9v_3__-_OpGaEAZH_9v_3__--OaGZFAZH_9v_3__6_OQDRGBHBgEnNZH_9u_3__-_OZFRGBHDQIjVQI3URBnNZH_9u_3__6_OQDRGBHBgEnN"
theorem oldCases5_ok : oldCases5.all Old.ok = true := by decide +kernel
def oldCases6 : List Old := records 1 "ZH79_33_f7_OQGZFAZH79_33_e7_OQGZFAZH_9-_3_-V5OsGxCBDEgEjRwEmQCBjVDBmUdH__-____8_NIDRGBHBQInNdH__e____8_NIDRGBHBQInNtc-3v_f_-9vNqe0ABBEgFjchByciB1FjBHF98-_n___e7vPQDRGBHBgEnN98-_v___-9vNqe0ABBEgFjchByciB1FjBHF98-_n__9e_9PYERGBHDQIjRQI3QAFnN98-_n__9e_8PYERGBHDQIjRQI3QAFnN98-_m__9e_9PiNaABGFgETRgE2QhAlNyAUUCB2U98-_n__9e7_PiNqABDCgETRyAUU98-_m__9e7_PQDRGBHBgEnN9-_______9vNIDRGBHBQInN9-7_______vNjGRFA9-7______9vNIDRGBHBQInN9-_f7__e__3LQP1DBEQwE0JwEnVwEyVhA3QhA1ZxAGVBNXZCBzFSBTYyNkVjBXRzBRRzBlR0J1YlJzR2FkM9-_f7__e___LQFjBA9-_f7__e_9_LIDRGBHBQInN9-7f7__e___LaEZGBHFwEiVwEnUyAFZyAUdTBnJ9-__-__Pb9_NqGZEA9-__-__Nb9_NIDRGBHBQInN9-___9_uv9_PQNjGA9-___9_uv9-PYERFBGDQITRQI2QAFWN9-__39_vv9_PIDRGBHBQInN9-__39_vv9-PIDRGBHBQInN9-__39_uv9_PYERFBGDQITRQI2QAFWN9-__39_uv9-PYERFBGDQITRQI2QAFWN9-_f39_uv9_PIWjFA9-_f39_uv9-PIWjFA9-7__9_uvf_PZEZCCGIQITRQI3QgE1NwEHJxAkUxA2RBBXNyAFFHHQITRQI3QgE1NwEHJxAkUBBXNyAFF9-7__9_uv9_PQNjGA9-7__9_uv9-PYERFBGDQITRQI2QAFWN9-7_39_vvf_PZGRFA9-7_39_uvf_PZEZCCGIQITRQI3QgE1NwEHJxAkUxA2RBBXNyAFFHHQITRQI3QgE1NwEHJxAkUBBXNyAFF9-7_39_uv9_PYEZCBGHQITRQI2QQInNgE1NwEkUwEHJAFWN9-7_39_uv9-PYEZCBGHQITRQI2QQInNgE1NwEkUwEHJAFWN9-7f39_uv9_PYEZCBGHQITRQI2QQInNgE1NwEkUwEHJAFWN9-7f39_uv9-PaEaBCGIQI1cQITRwE0JhA1QRBHJyAUdyA2RSBTcHHQI1cQITRwE0JhA1QRBHJyAUdSBTc9-_____t__9OyHZEA9-_____t__8OaGRFA9-_f7___7_9OQNjHA9-7____t__9OQNjGA9-7____t__8OQNjGA9-_f7__e___PQFjBA9-_f7__e__-PQFjBA9-_f7__e_9_PIDRGBHBQInN9-_f7__e_9-PIDRGBHBQInN"
theorem oldCases6_ok : oldCases6.all Old.ok = true := by decide +kernel
def oldCases7 : List Old := records 1 "9-7f7__e___PQFjBA9-7f7__e__-PQFjBA9-7f7__e_9_PQFjBA9-7f7__e_9-PQFjBA9__f7__e__3PQFjBA9__f7__e_93PIVjGBHDQQnVBB2JCF2N9_7f7__e__3PaERGBHDgEjRgE3QCBnN"
theorem oldCases7_ok : oldCases7.all Old.ok = true := by decide +kernel
def oldCases : List Old := [oldCases0, oldCases1, oldCases2, oldCases3, oldCases4, oldCases5, oldCases6, oldCases7].flatten
theorem oldCases_ok : oldCases.all Old.ok = true := by
  simp only [oldCases, List.flatten_cons, List.flatten_nil, List.all_append, oldCases0_ok, oldCases1_ok, oldCases2_ok, oldCases3_ok, oldCases4_ok, oldCases5_ok, oldCases6_ok, oldCases7_ok, List.all_nil, Bool.and_self]
theorem oldCases_sound (z : Old) (hz : z ∈ oldCases) : z.claim :=
  Old.sound z (List.all_eq_true.mp oldCases_ok z hz)
end Ququart.Algebra

/- Eight -/
namespace Ququart.Coverage
open Ququart.Algebra
set_option maxRecDepth 16000
set_option maxHeartbeats 64000000
def keys : List (Q 8) := [⟨1,2,3,4⟩,⟨1,2,3,5⟩,⟨1,2,3,6⟩,⟨1,2,3,7⟩,⟨0,2,3,4⟩,⟨0,2,3,5⟩,⟨0,2,3,6⟩,⟨0,2,3,7⟩,⟨0,1,3,4⟩,⟨0,1,3,5⟩,⟨0,1,3,6⟩,⟨0,1,3,7⟩,⟨0,1,2,4⟩,⟨0,1,2,5⟩,⟨0,1,2,6⟩,⟨0,1,2,7⟩,⟨0,5,6,7⟩,⟨1,5,6,7⟩,⟨2,5,6,7⟩,⟨3,5,6,7⟩,⟨0,4,6,7⟩,⟨1,4,6,7⟩,⟨2,4,6,7⟩,⟨3,4,6,7⟩,⟨0,4,5,7⟩,⟨1,4,5,7⟩,⟨2,4,5,7⟩,⟨3,4,5,7⟩,⟨0,4,5,6⟩,⟨1,4,5,6⟩,⟨2,4,5,6⟩,⟨3,4,5,6⟩,⟨0,1,4,5⟩,⟨0,2,4,5⟩,⟨1,2,4,5⟩,⟨0,3,4,5⟩,⟨1,3,4,5⟩,⟨2,3,4,5⟩,⟨0,1,4,6⟩,⟨0,2,4,6⟩,⟨1,2,4,6⟩,⟨0,3,4,6⟩,⟨1,3,4,6⟩,⟨2,3,4,6⟩,⟨0,1,5,6⟩,⟨0,2,5,6⟩,⟨1,2,5,6⟩,⟨0,3,5,6⟩,⟨1,3,5,6⟩,⟨2,3,5,6⟩,⟨0,1,4,7⟩,⟨0,2,4,7⟩,⟨1,2,4,7⟩,⟨0,3,4,7⟩,⟨1,3,4,7⟩,⟨2,3,4,7⟩,⟨0,1,5,7⟩,⟨0,2,5,7⟩,⟨1,2,5,7⟩,⟨0,3,5,7⟩,⟨1,3,5,7⟩,⟨2,3,5,7⟩,⟨0,1,6,7⟩,⟨0,2,6,7⟩,⟨1,2,6,7⟩,⟨0,3,6,7⟩,⟨1,3,6,7⟩,⟨2,3,6,7⟩]
def full : List (Q 8) := [⟨0,1,2,3⟩,⟨4,5,6,7⟩] ++ keys
def catalogue := (data.map Prod.fst) ++ oldCases.map Old.mask
def tree : Tree := eTree "5D5F5J5R1D1F1J1RtDtFtJtR9C9E9I9QlcpcxchdlapaxahblWpWxWhXlOpOxOhPtG1G5GlHpHxHtK1K5KlLpLxLtM1M5MlNpNxNtS1S5SlTpTxTtU34i2Bn5ie74y0Br5yc20g081B60ok81Bm1g281Bq1om81Bv4g88agwjxHu4gi91B20g6o8Bm1g6s8B60oqo8Bq1oqs8BokHy1wm8sBy5wm80B34qjBn5qL30yTn1yH746hBr56J706Sr16Ggwy3Gq1om8sBq5om80Byz4o8Rv4qsBn5qOv0ycn1yN746kB706Yz16Jz56Ggo03Gm1g28sBm5g280Bqz4ok9Byz4oo9Bv4itBv0ie34inB30ibr1qOz1qLr5yNz5yHgo03G60ok8sB64ok80Bqzoo8ayzwo8Zv4q4B34qyBv0y0B30yxBr16kBr56Yz16hBz56Sgo03G20g08sB24g080Bmzg48a6ywok9Byzwos9Bv4i5Bv0i2Bn1inBn5ib70qyBz1qjB74yxBz5yTgo03Gu0gi9sBu4gi90B2yg4o9Bmzg4s9B6yooo9Bqzoos9B30i5Bn1itB34i2Bn5ie70q4Br1qsB74y0Br5ycgwy3Gy1wqs-By5wss9Bskv4Bq1oqs-Byt4q4Rq5oss9Bskv4Bm1g6s-Bqt4qk0Byt4qo0Bm5g8s9BsknnDqtoq4a60oqo-Bytwq4Z64oso9Bskv4Bmtg64a20g6o-B6swqk0Bytwqs0B24g8o9Bskn2D2sg6o0Bmtg6s0Bu0g6o-B6soqo0Bqtoqs0Bu4g8o9Bskn5Dytwm4sByzwos-By5wss8Bskn2Bqtom4sBqzoos-Byr4o4Rq5oss8Bskn2Bmtg24sBmzg4s-Bqr4ok1Byr4oo1Bm5g8s8Bskn2B6sok4sBqroo4a6yooo-Byrwo4Z64oso8Bskn2B2sg04sBmrg44a2yg4o-B6qwok1Byrwos1B24g8o8Bskn2Busgi5sB2qg4o1Bmrg4s1Buyg4o-B6qooo1Bqroos1Bu4g8o8Bskn5Dyrwos1Byzwos9Bytwqs0By1wqs8Bsk3zCqroos1Bqzoos9Byn4o0Rqtoqs0Bq1oqs8BskvjDmrg4s1Bmzg4s9Bqn4ok1Byn4oo1Bmtg6s0Bm1g6s8BsknnDqnoo0a6qooo1B6yooo9Bynwo0Z6soqo0B60oqo8BskvyDmng40a2qg4o1B2yg4o9B6mwok1Bynwos1B2sg6o0B20g6o8Bskn2D2mg4o1Buqg4o1Bmng4s1Buyg4o9B6mooo1Bqnoos1Busg6o0Bu0g6o8BxH1K5KlLpLxL1M5MlNpNxN1S74y0B6yok80B60ok81Bu4oso8Bq5ost8B24wsk8By5w8s8B30i5Bo4G20g08sB24g080Bmzg48a6ywok9Byzwos9Bv4i5Bo4Gy1wqs-By5wss9Bskv4Bq1oqs-Byt4q4Rq5oss9Bn5qOnzycn1yNg4yzFm1g6s-Bqt4qk0Byt4qo0Bm5g8s9Brzier1qOr5yNg5wzFqtoq4a60oqo-Bytwq4Z64oso9B34qyB3yy0B30yxBgwyzFmtg64a20g6o-B6swqk0Bytwqs0B24g8o9B7yi2B70qyB74yxBgxwzFytwm4sByzwos-By5wss8B1M5MlNpN1S5SlTpT1Uv4i5Bn5ib74yxB60ok81Bm1g281B34g8sXgwjxH24g081Bm1g68a60wqk8By1wqs8Bv4itBo8Eq1om8sBq5om80Bv4qsBn5qOn1yN746kB706Yz16Jgxw3Gm1g28sBm5g280Bqz4ok6Bv4itB34inB30ibr1qOz1qLr5yNgwy3G60ok8sB64ok80Bqzoo8av4q4B34qyB30yxBr16kBr56Yz16hBgwy3G20g08sB24g080Bmzg48a6ywok7Bv4i5Bn1inBn5ib70qyBz1qjB74yxBgxw3Gq1oqs-Bq5oss9Bn5qOn1yN746kB706Y6yok8sBgxw3Gm1g6s-Bqt4qkyBm5g8s9B34inB30ibr1qOr5yN2yg08sBgwy3Gqtoq4a60oqo-B64oso9B34qyB30yxBr16kBr56Y2yg08sBgwy3Gmtg64a20g6o-B6swqkzB24g8o9Bn1inBn5ib70qyB74yxB6yok8sBgxw3Gqtom4sBqzoos-Byr4o4Rq5oss8Bs0l5Bmtg24sBmzg4s-Bqr4ok1Byr4oo1Bm5g8s8Bs0l5B6sok4sBqroo4a6yooo-Byrwo4Z64oso8Bshn5B2sg04sBmrg44a2yg4o-B6qwok1Byrwos1B24g8o8BpL5MlN7yi2B60ok8sB64ok80Bqzoo8ayzwo8Zn5ien1inBztqyBrty0Br56Yz16hBmzg28sBg4y3Gm1g6s-Bqt4qk0Byt4qo0Bm5g8s9BrziezzinB70qyBz1qL74y0Br5yN6yok8sBgxw3Gqtoq4a60oqo-Bytwq4Z64oso9Bv4q4BopGqtom4sBqzoos-Bq5oss8Bn5ie74y0B6yok80Bmzg280Bu4g8sXmtg8s9B6soso9By5ws8Zm1g-s1B60ouo1Bo0Fyrwos1Byzwos9Bytwqs0By1wqs8B1K5KlLpL1M5MlNpN1Sn5qL74y0B6yok80B60ok81Bmzg280Bm1g281Bu4g8s8B24gst8Bq5os8ay5ws8Zo4G20g08sB24g080Bmzg48a6ywok7Bo4Gq1oqs-Bq5oss9Bn5qOnzycn1yN746kB706Y7y6JgxwzFm1g6s-Bqt4qkyBm5g8s9Brzie34inB30ibr1qO3yqLr5yNgwyzFqtoq4a60oqo-B64oso9B34qyB3yy0B30yxBr16kBr56Yrz6hBgwyzFmtg64a20g6o-B6swqkzB24g8o9B7yi2Bn1inBn5ib70qyBnzqjB74yxBgxwzFqtom4sBqzoos-Bq5oss8Bn1yN706Y6yok8sBmzg28sB20g68amtg6s-Bq1oq8a6soqo-Bm5g-s1B64ouo1B34i2B3sieo5Bmtg24sBmzg4s-Bqr4okyBm5g8s8B30ibr1qO2yg08sBqzom8sBm1g68a2sg6o-B60oq8aqtoqs-B24g-o1Bq5ous1B7yi2Bo4D6sok4sBqroo4a6yooo-B64oso8B30yxBr16kB2yg08sBqzom8sBm1g68a2sg6o-B60oq8aqtoqs-B24g-o1Bq5ous1Bnti2Bn5ienrqyBnzqjBoyG2sg04sBmrg44a2yg4o-B6qwokzB24g8o8Bn1inB70qyB6yok8sBmzg28sB20g68amtg6s-Bq1oq8a6soqo-Bm5g-s1B64ouo1Bo4Gmngr4fqng74fyngr5fmrgt0fqrg90fyrgt1fmtotwfqto9wfytotxfskn5D2mgr4X6mg74X2qgt0X6qg90X2sotwX6so9wXskn5Dumgr4Puqgt0PusotwPskn5Dskn5Dmzgv0eqzg_0eyzgv1em1ovweq1o_wey1ovxeskn5D2ygv0W6yg_0W20ovwW60o_wWskn5Duygv0Ou0ovwOskn5Dskn5Dm5wvwdq5w_wdy5wvxdskn5D24wvwV64w_wVskn5Du4wvwNskn5Dskn5Dskn5Dskn5Dskn5Dskn5Duygixfu0gi1fu4gi5f2yg0wf20g00f24g04f6yokwf60ok0f64ok4fskntBuqgixeusgi1e2qg0we2sg00e6qokwe6sok0eskn2Bumgixd2mg0wd6mokwdskv4Bs0l5Bmzg2wXm1g20Xm5g24XqzomwXq1om0Xq5om4XskntBmrg2wWmtg20WqromwWqtom0Wskn2Bmng2wVqnomwVskv4Bs4m5ByzwmwPy1wm0Py5wm4PskntByrwmwOytwm0Oskn2BynwmwNskv4Bshn5BskntBskn2Bskv4B5F5J5R1DynwmwNyrwmwOyzwmwP1F1J1RtDqnomwVqromwWqzomwXtFtJtR9C6mokwd6qokwe6yokwf9E9I9QlcpcxchdlapaxahblWpWxWhXlOpOxOhPtG1GlHtK1KlLtM1M5MlNpNxNtS1SlTtU74y0Br5yc60ok81Bq1om81Bv4os8agxhxHu4gi91B20g6o8Bm1g6s8B60oqo8Bq1oqs8BohHm1g28sBm5g280Br1qOz1qLr5yNz5yHg5w3G20g08sB24g080Bmzg48a70qyBz1qjB74yxBz5yTgxw3Gu0gi9sBu4gi90B2yg4o9Bmzg4s9B70q4Br1qsB74y0Br5ycgxw3Gy1wqs-By5wss9B746hBr56J706Sr16Ggxw3Gq1oqs-Byt4q4Rq5oss9B746kB706Yz16Jz56Ggxw3Gm1g6s-Bqt4qk0Byt4qo0Bm5g8s9Bs0l5Bqtoq4a60oqo-Bytwq4Z64oso9Br16kBr56Yz16hBz56Sg5w3Gmtg64a20g6o-B6swqk0Bytwqs0B24g8o9Bs4m5B2sg6o0Bmtg6s0Bu0g6o-B6soqo0Bqtoqs0Bu4g8o9BxNtS1S70q4B74y0Bgxw3G20g08sB24g080Bmzg48ar1qsB70qyBz1qjBr5yc74yxBz5yTgxw3G2yg4o9Bmzg4s9B70q4Br1qsB74y0Br5ycgxw3Gy1wqs-By5wss9B746hBr56J706Sr16Ggxw3Gmtg24sBmzg4s-Bm5g8s8Bskn2B2sg04sBmrg44a2yg4o-B24g8o8Bskn2Busgi5sB2qg4o1Bmrg4s1Buyg4o-Bu4g8o8Bskn2Bmrg4s1Bmzg4s9Bmtg6s0Bm1g6s8Bs0l5Bmng40a2qg4o1B2yg4o9B2sg6o0B20g6o8Bs4m5B2mg4o1Buqg4o1Bmng4s1Buyg4o9Busg6o0Bu0g6o8B1KlL1M5MlNpNxN1S74y0B60ok81Bu4oso8Bq5ost8B24wsk8By5w8s8BohH20g08sB24g080Bmzg48a70qyBz1qjBr5yc74yxBgxw3Gy1wqs-By5wss9B746hBr56J60ok81Bq1om81Bv4os8agxhxHq1oqs-Byt4q4Rq5oss9Bn5qOnzycn1yN746kB706Yz16Jgxw3Gm1g6s-Bqt4qk0Byt4qo0Bm5g8s9Br1qOr5yNg5w3Gqtoq4a60oqo-Bytwq4Z64oso9B34qyB3yy0B30yxBr16kBr56Yz16hBgwyzFmtg64a20g6o-B6swqk0Bytwqs0B24g8o9B70qyB74yxBgxw3Gmtg24sBmzg4s-Bm5g8s8Bs0l5B2sg04sBmrg44a2yg4o-B24g8o8B5MlNpN74y0B60ok81Bu4oso8Bq5ost8By5ws8ZohHq1oqs-Byt4q4Rq5oss9B70qyBnzycn1yNz16J64ok81Bg4yzFm1g6s-Bqt4qk0Byt4qo0Bm5g8s9B70qyBz1qL74y0Br5yNgxw3Gqtoq4a60oqo-Bytwq4Z64oso9Bv4q4BopGqt46w-Byt4qx-Bmngr4Zmrgt0ZmtotwZskntB6sw6w-Bytw6x-B2mgr4Rivgr4a2qgt0R2sotwRskntB6soqx-Bqto6x-Bumgr4Ryugr4Rivgr4Zuqgt0RusotwRskntBskntBiv440-Bq146w-By14qx-Bmngr8Zmzgv0Zm1ovwZskn2Byuw40-B60w6w-By1w6x-B2mgr8Ri3gr8a2ygv0R20ovwRskn2Bquoo1-B60oqx-Bq1o6x-Bumgr8Ry2gr8Ri3gr8Zuygv0Ru0ovwRskn2Bskn2Biv48w9Bq548w9By54sx9Bmrgt8Zi34-w1Bmzgv4Zm5wvwZs0l5Byuw8w9B64w8w9By5w8x9B2qgt8Ri7gt8ay2w-w1B2ygv4R24wvwRs4m5Bquosx9B64osx9Bq5o8x9Buqgt8Ry6gt8Ri7gt8Zq2oux1Buygv4Ru4wvwRlWxWhXlOxOhPtG1GlH1KlLtMr16kB706Y6sok0-Bqtom0-Bv0oq8agphxHu0gi1-B2sg6o0Bmtg6s0B6soqo0Bqtoqs0B3yy0Bnzyc20g08sB24g080Bm1g28sBm5g280BggzrDmtg24sBmzg4s-Bm5g8s8Bs0l5B2sg04sBmrg44a2yg4o-B24g8o8BtM706Y6sok0-Bu0oqo8Bq1oqt8B20wqk8By1w6s8BnzqjBrty0Bm1g28sBm5g280Bmt4qk0Byt46o0BxZw7g5x1Bw7g511Bu0gi1-Bmtg6sW6soqo0Bqtoqs0B70q4BoyGmrg4s1Bmzg4s9Bmtg6s0Bm1g6s8Bs0l5Bmng40a2qg4o1B2yg4o9B2sg6o0B20g6o8BlLtMr16kBqtom0-Bu0oqs8B60oqt8Bm14qk8By146o8BohHu0gi1-Bmtg6sW6soqo0Bqtoqs0B70q4BoyGmtg24sBmzg4s-Bm5g8s8BtMr16kBqtom0-Bu0oqs8B60oqt8Bm14qk8By146o8BotBu0gi1-B6soqo0Bqtoqs0Br1qsBz1qLoyGusgi1mBu0gi1nB2mg4o1Bmng4s1B1Kr16kBqtom0-B60oq8am14qk8By146o8B3yy0Bnr6Y20g08sB24g080Bmtg24sBmzg48am5g8s8B7sqjB2swqk0Bytw6s0BskntB2sg04sBmrg44a2yg4o-B24g8o8Brty0B706Y6sok0-Bq1om0-B20wqk8By1w6s8Bmt4qk0Byt46o0BnzqjBm1g28sBm5g280BxZw7g551Bw7g59Kqt46w-Byt4qx-Bmngr4Zmrgt0ZmtotwZskntB6sw6w-Bytw6x-B2mgr4Rivgr4a2qgt0R2sotwRskntBumg44vBusg6w-BskntBiv440-Bq146w-By14qx-Bmngr8Zmzgv0Zm1ovwZs0l5Byuw40-B60w6w-By1w6x-B2mgr8Ri3gr8a2ygv0R20ovwRshv4Du0g-w1Bskn2Bpau4wv0hBxa24wvkiBhbm5wvkjBlWuyg-4sB2ygu5sBmzg-5sBpWxWhXlOuqg481B2qgo91Bmrg491BpOxOhPshn5Dmn4o4pBmt4qw-Bqt46w-Byt4qx-BskntB2mwo4pB2swqw-B6sw6w-Bytw6x-Bivgr4askntBumoo4qBusoqw-B6soqx-Bqto6x-Byugr4Rivgr4ZskntBvqg44vB3qgo5vBnrg45vBskntBmn4o8pBiv4o0-Bm14qw-Bq146w-By14qx-Bs0l5B2mwo8pByuwo0-B20wqw-B60w6w-By1w6x-Bi3gr8as4m5Bumoo8qBquoo0-Bu0oqw-B60oqx-Bq1o6x-By2gr8Ri3gr8Zshn5DmuBvyg481B3ygo91Bnzg491Buqooo-B2qwok-Bmr4ok-Bshn5Div48w9Bq548w9By54sx9BnrgtsPi34-w1BnzgvsOn5wvsMmn4ok1Bmtg8s9Bm1g-s1Bs0l5Byuw8w9B64w8w9By5w8x9B3qgtoPi7g98ay2w-w1B3ygvoO34wvoMm5wvkjB2mwok1B2sg8o9B20g-o1Bs4m5Bquosx9B64osx9Bq5o8x9Bvqgtk9By6g9o9Bi7g9s9Bq2oux1BvygvkyBv4wvkiB24wv0Rm5wv0Zumooo1Busg8o9Bu0g-o1Bshn5Ds0l5Bs4m5Bxchdlapau4wv0hB64w_wVq5w_wdxahblWpWu0ou4sB60ou5sBq1o-5sBxWhXlOpOusoq80B6soq90Bqto690BxOhPtG1GlHtK1KlL1Mz16hBz56Sztwm81B20wqsPgqx5Hmtg64a20g6o-BytwqsO24g8o9BvyqyBz16Jz56Gg6w3Gmtg24sBmzg4s-Bm5g8s8Bz16Jz56Gztwm81B2swqsO20wqsPgqx5H2sg04sBmrg44a2yg4o-B24g8o8Bz16hBz56Sztwm81B20wqsPgqx5Huygix-B2qg4o1Bmrg4s1Bskn2Bmrg4s1Bmzg4s9Bmtg6s0Bm1g6s8Bs0l5Bmng40a2qg4o1B2yg4o9B2sg6o0B20g6o8BtKz16hBytwqs-Bm14qoPy5wus1BvyyxBnzyToeuygix-Bmrg4sWztyxBz56Sz1wm4vBgqx5Huqgix1Buygix9B2mg4o1Bmng4s1B1KlL1Mz16hB20wqsPytwqs-Bm14qoPy5wus1B34qyBn5qOomGmtg64a20g6o-BytwqsO24g8o9BopGmtg24sBmzg4s-Bm5g8s8BztqOz16Jz5wm0-B2swqsO20wqsPgqx5H2sg04sBmrg44a2yg4o-B24g8o8BztqyBz16hBz5wm0-B20wqsPgqx5Hyt464iBmngr4Zmrgt0ZmtotwZskntBytw64jB2mgr4Rivgr4a2qgt0R2sotwRskntBvsoq4nB7soq5nBrto65nB2swqk-Bytw6s-Byuw6w-Bmt4qkyBiv4q4hBumgr4Ruqg8osBskntBskntBiv440-By1468iBmngr8Zmzgv0Zm1ovwZskn2Byuw40-By1w68jB2mgr8Ri3gr8a2ygv0R20ovwRskn2Bquoo1-Bv0oq80B70oq90Br1o690B6swqk-B20wqk-By1w6s-By2w6w-Bm14qk6Bi34q8hBqt4qk-Bumgr8Rusos8qBuyg-osBskn2Bskn2By5488iBiv48w9Bmrgt8Zi34-w1Bmzgv4Zm5wvwZskv4Dy5w88jByuw8w9B2qgt8Ri7gt8ay2w-w1B2ygv4R24wvwRskv4Duqgt8Ry6gt8Ri7gt8Zqugtk9Busot8hB6so9wXqto9wfuygv4Rq2gvk1Bu0ov4hB60o_wWq1o_wev4wvksB74w_osBr5w_ssB24g8o8Bm5g8s8By5ws8Zskv4Dpau4wv0hB64w_wVq5w_wdskv4Dvqgtk9Bqug9o9By6g9o9Bi7g9s9Busot8hB6so9wXqto9wfvygvkyBq2g_o1Bu0ov4hB60o_wWq1o_wev4wvkiB74wv0Rr5wv0Z24wv0iBm5wv0jBumgix1By5ws8Zskv4Drtot8Zr1ov4Zr5wv0Zskv4Di9hB7sot8R70ov4R74wv0Rskv4Dpcxchdlau4wvwN24wvwVm5wvwdpaxahblWu0g-4sB20gu5sBm1g-5sBpWxWhXlOusg680B2sgq90Bmtg690BpOxOhPtG1GlHtK1KlL5MpNxNtS70qyBr1qO74yxBr5yNgxw3G2yg4o9Bmzg4s9B70q4Br1qsBz1qjB74y0Br5ycz5yTgxw3Gy1wqs-By5wss9BnzqjB3yqL746hBr56J706Sr16Ggxw3Gq1oqs-Byt4q4Rq5oss9BnzqsBvyqO746kB706Yz16Jz56Ggxw3Gqtoq4a60oqo-Bytwq4Z64oso9B3yq4BvyqyBr16kBr56Yz16hBz56Sg5w3Gmzg2w-Bskn2B2yg0w-Bmrg44askn2Buygix-B2qg4o1Bmrg4s1Bskn5Dmrg2w1Bmzg2w9BsknnD2qg0w1B2yg0w9Bmng40askn2Duqgix1Buygix9B2mg4o1Bmng4s1B1KlL5MpNxN70qyBr1qO74yxBr5yNgxw3Gy1wqs-By5wss9BnzqjB3yqL746hBr56J60ok81Bq1om81BggzrDq1oqs-Byt4q4Rq5oss9BnzqsB70qyBo5Bqtoq4a60oqo-Bytwq4Z64oso9B3yq4BopGmzg2w-BskntD2yg0w-Bmrg44a5MpN70q4Bz1qL74y0Bgxw3Gq1oqs-Byt4q4Rq5oss9B70qyBnzyc74yxBo2Bqtoq4a60oqo-Bytwq4Z64oso9BohHmn4q4hBqt4q4hByt4q4iBmr4s0hBskn5D2mwq4hB6swq4hBytwq4jBivgr4a2qws0hBskn5Dumoq4iB6soq4iBqtoq4jByugr4Rivgr4Zuqos0iBskn5Dvsg64nB3sgq5nBntg65nB6soqo-Bqtoqs-BytwqsOskn5Div440-Bmn4q8hBq14q8hBy14q8iBmz4u0hBskn5Dyuw40-B2mwq8hB60wq8hBy1wq8jBi3gr8a2ywu0hBskn5Dquoo1-Bumoq8iB60oq8iBq1oq8jBy2gr8Ri3gr8Zuyou0iBskn5Dv0g-0mB30gu1mBn1g-1mB60ouo1Bq1ous1By1wusNusgi1-B2sg00-Bmtg20-Bmug80nBskn5Dmr4s8hBq54s8hBy54s8iBiv4sw9Bmz4u4hBi34uw1Bskn5D2qws8hB64ws8hBy5ws8jByuwsw9Bi7gt8a2ywu4hBy2wuw1Bskn5Duqos8iB64os8iBq5os8jBquosw9By6gt8Ri7gt8Zuyou4iBq2ouw1Bskn5Dv4wvksB34wvosBn5wvssBusoso9B64oso9Bq5oss9By5wssP2swsk9Bmt4sk9Bmuotk8Bu0ouo1B20wuk1Bm14uk1Bm2ovk0Bskn5DntotsPn1ovsOn5wvsNskn5D3sotoP30ovoO34wvoNskn5Dvsotk8Bv0ovk0Bv4wvksBskn5Duygixfu0gi1fu4gi5f2yg0wf20g00f24g04f60ok0f64ok4fskntBuqgixeusgi1e2qg0we2sg00e6sok0eskn2Bumgixd2mg0wds0l5B7mokssB7qoks0B7yoks8Bs0l5Bmzg2wXm1g20Xm5g24Xq1om0Xq5om4XskntBmrg2wWmtg20Wqtom0Wskn2Bmng2wVs4m5BrnomosBrromo0Brzomo8Bs4m5By1wm0Py5wm4PskntBytwm0Oskn2B1Jytwm4pB1Ry1wm8pBtDqnomwVqromwWqzomwXtFmng20iBmtg20Wm1g20XtJtR9C6mokwd6qokwe6yokwf9E2mg00jB2sg00e20g00f9I9QlcpcxchdlapaxahblWpWxWhXlOpOxOhPtGtK1KlLtM5MpNtS1Sn5qLz5yHmzg280Bu4g8s8B24gst8B64ws8Zr54soPgzxwH24g080Bmzg48a70qyBotEu0gi9sBu4gi90B2yg4o9Bmzg4s9B70q4Br1qsB34qjBn5qL74y0Br5ycz5yTgxw3Gq1oqs-Bq5oss9B746kB706Yz56Ggxw3Gqtoq4a60oqo-B64oso9Br16kBr56Yz56Sg5w3Gu0g6o-B6soqo0Bqtoqs0Bu4g8o9Bshv4Bmzg4s-Bm5g8s8Bs0l5Bmrg44a2yg4o-B24g8o8BtM5MnzqjBm5g280Buyg4sX70qyBrtqL64ok81Bu0oqo8Bq1oqt8Bq5oss9BtYxZw7g5x0Bw7g550BxZw7g510Bw7g590Bqtoq4a60oqo-B64oso9Bv4q4BvyqyBn5qLv0y0Bz5yHr56Ygo0zFu0g6o-B6soqo0Bqtoqs0Bu4g8o9B70q4BnzqjBn5qL74y0Bz5yHgxw3Gusgi5sB2qg4o1Bmrg4s1Buyg4o-Bu4g8o8B5MpN1S70q4Bz5yH64ok81Bu0oqo8Bq1oqt8B24wssPm54so8Bq548o8BnzqsBo5B24g080Bmzg48ar1qsB70qyBz5yT64ok81Bq5om81Bv0oq8agphxHq1oqs-Bq5oss9BnzqsBn5qO746kB706Yz56Ggxw3Gqtoq4a60oqo-B64oso9B3yq4B34qyBr16kBr56Yz56SgwyzGuqg4o1Buyg4o9Busg6o0Bu0g6o8B1KlL5MpN1Sn5qL74y0B60ok81Bmzg280Bu4g8s8B24gst8Bq5os8ay5ws8ZohH24g080Bmzg48a70qyBotEq1oqs-Bq5oss9Bn5qOnzyc746kB706Ygxw3Gqtoq4a60oqo-B64oso9B34qyB3yy0Br16kBr56YgwyzGmzg4s-Bm5g8s8Br1qO60oq8aqtoqs-Bq5ous1B3yqL7syc24g080B64ok4vBskntBmrg44a2yg4o-B24g8o8B70qyBq1oq8a6soqo-B64ouo1BnzqjBrty0Bm5g280Bq5om4vBtYxZw7g5h1Bw7g5p1BxZw7g5l1Bw7g5t1Bmr4o0Oqt4q4hBskntB2qwo0O6swq4hBivgr4askntB6soqx-Bqto6x-Bumgr4Ryugr4Rivgr4Zuqgt0RusotwRskntB2qgo1-Bmrg41-Byugro-Bivgrs-BskntBmz4o0Piv4o0-Bq14q8hBs0l5B2ywo0Pyuwo0-B60wq8hBi3gr8alOpOhPtGtK1KlLz56S24wss8B64w8s8Bm54so8Bq548o8BvyqyBu0gi9sBu4gi90Bmzg4sX7sqjBrty0Bq1om0-Bvsoq4agphxGmzg4s-Bm5g8s8BtM5M34qjBz5yTu4g8o7B74wssPgyxwH64ok4vBqtoq4av0y0Bz5yHr16kBuygi9sBu4gi91Bq5om81Bgpx9Cu0g6o-B6soqo0Bqtoqs0Bu4g8o9Br1qsB34qjB74y0Br5ycz5yTg5w3G24g04nBmrg44avyqyBz56Su0gi9sBu4gi90Bmzg4sX64ws8Zm54so8Bq548o8B7sqjBrty0Bq1om0-Bvsoq4agphxGusgi5sB2qg4o1Bmrg4s1Buyg4o-Bu4g8o8B34qyBz56Sm5g88a74wssPgyxwHuqg4o1Buyg4o9Busg6o0Bu0g6o8B1KlL34qyBu4g8o8Bm5gst8B64wsk8By5wss8Br1qOrty0Br5om0-B6soq4agpx5Hmzg4s-Bm5g8s8Br1qOqtoqs-Bq5ous1B74y0B7sycgxg_F24g04nBmrg44aopGmr4o0Oqt4q4hBtGz5yH24wss8B64w8s8Bm54so8Bq548o8BsuyzCuqg4o1Buyg4o9Busg6o0Bu0g6o8B1K5MlT34qjBr5ycq1om81Bu4g8o8Bm5gst8B64os8ay5wssPoxFm5g280Br1qOq5om81Bs0ltB64ok4vBr16kBq5om81Bshv4B24g04nB5MnzqjBm5g280BpVtY5YpZxZw01n6xBsuyzCy54s8Rs0ltBq5os8ay5ws8Zwrq4lzB64oso8Bq5oss8BxZw01n-xBsuyzCq5om81Bs0ltB64ok4vBlTpVtYlZpZxZwh_yiyBw-gt9yBy54s8Rshv4Bq54sk8By54so8Bw-gt5yBm5g8sXq5ossXxZwh_ymyBw-gthzBq5om81Bshv4Bm5g280BpVtYpZxZwk_mqyBwuqstzBy54s8RwuqspzBq5ossXxZwk_muyBwuqsxzBq5om81BtYxZwx1zyyBw7g51zBxZwx1z2yBw7g55zB6soqx-Bqto6x-Bumgr4Rivgr4Zuqgt0RusotwRskntB2qgo1-Bmrg41-BivgrsWskntBquoo1-B60oqx-Bq1o6x-Bumgr8Ry2gr8Ri3gr8Zuygv0Ru0ovwRshv4Bmugo1-B2ygo1-Bmzg41-By2gro-Bi3grs-BpWumgroPuygvoNu0ovoMpOxOhPtK1KlLtM5M34qjBu4g8o8Bm5gst8B64wsk8By5wss8Br1qsBrtqL706Sr5om0-BgpxrDqtoq4a60oqo-B64oso9Bv4q4B34qyBn5qLr16kBr56Yz56Sg5w3Gu4gi5vB6soqo0Bqtoqs0B70q4Br1qsB34qjBn5qL64ok81Bq5om81BgpxrDm5g24nBr1qOrtqLr5om0-Busoqs0B6soqt0B60oq8agpx5H24g04nBmrg44a70qyB7sqjB74ok0-Busoqo0Bqtoqt0Bq1oq8agph5Husgi5sBu4gi5nB2qg4o1Bmrg4s1B5Mr1qsB60oq8aqtoqs-Bq5ous1BohHqtoq4a60oqo-B64oso9BohHmr4o0Oqt4q4hBs0l5B2qwo0O6swq4hBivgr4asui2Duqoo0Wusoqw-B6soqx-Bqto6x-Byugr4Rivgr4Zsui5Dquoo1-B60oqx-Bq1o6x-Bvmgrk6BvygvkqBv0ovkiBuqg4o1Busg6o0Bu4g-o0Bsym5Div48w9Bq548w9By54sx9Bmrgt8Zi34-w1Bmzgv4Zm5wvwZs0l5Byuw8w9B64w8w9By5w8x9B2qgt8Ri7gt8ay2w-w1B2ygv4R24wvwRshv4Bquosx9B64osx9Bq5o8x9Buqgt8Ry6gt8Ri7gt8Zq2oux1Buygv4Ru4wvwRshv4Bpau4wv0hBshv4Bquosx9B64osx9Bq5o8x9Bvqgtk9By6g9o9Bi7g9s9Bq2oux1BvygvkyBv4wvkiB24wv0Rm5wv0Zumooo1Busg8o9Bu0g-o1Bshn5DqtotsPivots8Bq1ovsOi3ovs0Bs0l5B6sotoPi9ot8ayuoto8B60ovoOy2ovo0Blapaxa24ws0nB64w80nBy5w81nBhblWpWhXlOpOhPtGtK1Kr16Gu0oqsXqtoqs-Bq5ous1B3yy0Bnzycvyg48aggj1H2yg0w-Bmrg44artyHusoqsWq1oqs-Bq5oss9BojDusgi5sB2qg4o1Bmrg4s1Buyg4o-Bu4g8o8Br16kBr56Yrtom81Bu0oqsXgpx5Huqg4o1Buyg4o9Busg6o0Bu0g6o8B1Kr16kBqtoqs-Bq5ous1B3yy0Bnzycnr6Yn5g2w-BggzrD2yg0w-Bmrg44arty0Br56Yr1om4vBgpx5Hmr4o0Oqt4q4hBskntBqtoq5jBumgr4Rivgr4Zuqgt0RusotwRskntB2qgo1-Bmrg41-BivgrsWskntBmz4o0Piv4o0-Bq14q8hBlOpOtG3q6G2yg0w-Buqg4o1Bmrgot1BrtyHq5om4vBusoqsWv0ycojDuqg4o1Buyg4o9Busg6o0Bu0g6o8Br5ycqtom4vBu4ossXm54sk6B3qqO3yqLgwi6Hqtoq5jBumgr4Ruqgt0RusotwR3q6G2yg0w-Bmrg44av4q4Bv0y0Br56Yuygi9sBgo03G2qgo1-Bmrg41-BskntBquoo1-Bq1oq9jBumgr8Ri3gr8Zuygv0Ru0ovwRlOhPtK1Kvs6kBu4gi5vBqtoqsWnzqsB3yy0BggzrD2yg0w-Bmrg44arty0Bq5om4vBusoqsWnzycojDusgi5sBu4gi5nB2qg4o1Bmrg4s1BnzqsBozEmr4o0Oqt4q4hB3yyH2qg0w-Bmzg48av4qsBr5ycvs6kBuqgi5sBgok_Fuqg40-B2qgo1-Bmrg41-Busg6wWivgrsOskntBmugo1-B2ygo1-Bmzg41-Bi3grsXpWumgroPuygvoNu0ovoMpOhPsym2Dmr4o0Oqt4q4hBs420Duqoo0WusoqwWqtoq4jBivgr4Zs420Dquoo1-Bq1oq9jBvmgrk6BvygvkqBv0ovkiBuqg4o1Busg6o0Bu4g-o0B3qqsBmrg44ar56Yqtom4vBm54sk6Bjvq4BotBq548wXiv48w9Bmrgt8Zi34-w1Bmzgv4Zm5wvwZlWpWlOpOtGtK1Kr16Gqtom0-Bu0oqsX3yqLuyg4o7BskntB2yg0w-BrtqLq1om0-BusoqsWtStUtYw7gt9zBw7gth0Bu4gi91Bsxt4Bu0gi9sBu4gi90BskntBusgi5sB2qg4ozBuyg4o-Bu4g8o8Br1qsBqtom0-Bu0oqsX3yq4Bwuqsl0Buqg4o1Buyg4o9Busg6o0Bu0g6o8B1Kr1qOqtom0-B3yqLskntB2yg0w-BrtqLq1om0-BtYw7gtp0Bw7gtt0Bqtoq5jBumgr4Ruqgt0RusotwRskntB2qgo1eskntBquoo1-Bq1oq9jBumgr8Ruygv0Ru0ovwRsk3zC2ygo1fmugo1-Bsk3zC34ws8sB74w88sBz5w89sBm54so9Bq548o9Bi74sx9B2qgt8Ru4g-ozB2yg-o0Bsk30Dquosx9B64osx9Bq5o8x9B24ws0Py5ws8rBy6ws8sBuqgt8Ri7gt8Zq2oux1Buygv4Ru4wvwRshv4Bpau4wv0hBshv4Bquosx9B64osx9Bq5o8x9B24ws0Py5ws8rBy6ws8sBvqgtk6Bi7g9sXq2oux1BvygvkyBv4wvkiBm5wvojBumooo1Busg8o9Bu0g-o1Bsk30Dxchdlapau4wv0hB64w_wVq5w_wdxahblWpWu0ou4sB60ou5sBq1o-5sBxWhXlOpOusoq80B6soq90Bqto690BxOhPtGtK1Kz56G24wssPm54soPvyqOnzqjB3yqLmrg2w-Bggj1Hmrg44a2yg4o-B24g8o8BvyqyBnzqjBn5qLz5yHg4yzGuygix-B2qg4o1Bmrg4s1B34qyBn5qOz56S2yg080Bmzg280BgwzrDuqgix1Buygix9B1Kn5qO24g88amrg8s8By54soPmzg-s0BopGmrg44a2yg4o-B24g8o8BopGmr4o0OskntB2qwo0Oivgr4askntBvsoq4nB7soq5nBrto65nByuwq4hBiv4q4hBumgr4Ruqg8osBskntB2qgo1-Bmrg41-Byugro-Bivgrs-BskntBmz4o0Piv4o0-Bs0l5B2ywo0Pyuwo0-Bi3gr8alOpOusoq80B6soq90Bqto690BhPtGz5yH24wssPm54soPtKnzqjBmrg2w-Buyg4sXopGuygix-B2qg4o1Bmrg4s1BopGuqgix1Buygix9B1Kn5qO24g88amrg8s8By54soPmzg-s0BopG24g04nBmrg44aopGmr4o0Os4uyDvsoq4nB7soq5nBrto65nBiv4q4hBumgr4Ruqg8osBskntB2qgo1-Bmrg41-BivgrsWskntBquJv0oq80B70oq90Br1o690By2wq8hB6swqk-Bi34q8hBqt4qk-Bumgr8Rusos8qBuyg-osBs4u4Dmugo1-B2ygo1-Bmzg41-By2gro-Bi3grs-BpWumgroPu0ou4sB60ou5sBq1o-5sBuygvoNpOusoq80B6soq90Bqto690BxOhPsym5Dmr4o0Oz56S24wssPm54soP3qqOvqqjBggjtG2qwo0Oivgr4az56G24wssPm54soPnrqyBvqqjBggz5Cuqoo0Wvsoq4nB7soq5nBrto65nByuwq4hBiv4q4hBs4u4DquJv0oq80B70oq90Br1o690B6swqk-Bqt4qk-Bvmgrk6Busos8qBvyg-wVuqgix1B34qjBn5qL2qg04nBmrg24nBgwzrDy5488iBiv48w9Bmrgt8Zi34-w1Bmzgv4Zm5wvwZs0l5By5w88jByuw8w9B2qgt8Ri7gt8ay2w-w1B2ygv4R24wvwRlWpWu0ou4sB60ou5sBq1o-5sBhXlOpOusoq80B6soq90Bqto690BhPtGnzyTnr6Sn5g2w-Buqg4sWuyg4sXggz5Huqgix1Buygix9BnrqyBn5qOnzqjBggz5Hmr4o0Ovm6Suqgix1Buygix9Bn5qOnzqjBg4yzGvsoq4nB7soq5nBrto65nBiv4q4hBumgr4Ruqg8osBnr6Smzg4s-Bm5g8s8BvyqOskntBmrgo5rBivgrsWvyqyBumgix9Buqgix-Bmzg4sXusg6wW6soq4Xqtoq4fquoq4nBotEmz4o0Piv4o0-BskvyDquJv0oq80B70oq90Br1o690B6swqk-Bi34q8hBqt4qk-Bumgr8Rusos8qBuyg-osBnzyTmrg4s-Bm5g-s0BvqqLmug40WskvyDmzgo9rBmugo1-Bi3grsXpWumgroPu0ou4sB60ou5sBq1o-5sBuygvoNn5qOnr6Sg4i_EquJv0oq80B70oq90Br1o690B6swqk-Bqt4qk-Bvmgrk6Busos8qBvyg-wVvqqjBgok2Guqgt8Ry6gt8Ri7gt8Zqugtk9Busot8hB6so9wXqto9wfuygv4Rq2gvk1Bu0ov4hB60o_wWq1o_wev4wvksB74w_osBr5w_ssB24g8o8Bm5g8s8By5ws8Zskv4Dpau4wv0hB64w_wVq5w_wdxa24wvkiBhbm5wvkjBlWuyg-4sB2ygu5sBmzg-5sBpWu0ou4sB60ou5sBq1o-5sBxWhXlOuqg481B2qgo91Bmrg491BpOusoq80B6soq90Bqto690BxOhPtGz5yTw7os3wBxZw7os7wBw7os_wBskntBivgr4askntBumoo4qBvsoq4nB7soq5nBrto65nByuwq4hBiv4q4hBz56SskntBvqg44vB3qgo5vBnrg45vByuwo0Oiv4o0OskntBiv4o0-Bskv4Dyuwo0-Bi3gr8askv4DquJumoo8qBv0oq80B70oq90Br1o690By2wq8hB6swqk-Bi34q8hBqt4qk-Busos8qBz5yTskv4DmuBvyg481B3ygo91Bnzg491Buqooo-By2wo0P2qwok-Bi34o0Pmr4ok-Bshn5Dy5488iBiv48w9BnrgtsPi34-w1BnzgvsOn5wvsMskv4Di7pBy5w88jByuw8w9B3qgtoPy2w-w1B3ygvoO34wvoMm5wvkjBskv4Dvqgtk9Bqug9o9By6g9o9Bi7g9s9Busot8hB6so9wXqto9wfvygvkyBq2g_o1Bu0ov4hB60o_wWq1o_wev4wvkiB74wv0Rr5wv0Z24wv0iBm5wv0jBumgix1By5ws8Zskv4Drtot8Zivots8Br1ov4Zi3ovs0Br5wv0Zskv4Di9hB7sot8Ryuoto8B70ov4Ry2ovo0B74wv0Rskv4Dmuoto8By8oto8Bi9ots8Bm2ovo0BpcusotoPu0ovoOlau4g80nB24gs1nBm5g81nBpaxahbpWxWhXpOxOhPtGtK1KlL5MnzqjBuyg4s9B2ygot9B70qyBr1qOrtqL64ok81Br5om0-BgpxrDqtoq4a60oqo-B64oso9B3yq4BvyqyBr16kBr56Yz56Sg5w3Gmzg2w-B7sqjBqtoq4a60oqo-B64oso9B3yqLr16kBq5om81Buyg4o7BskntB2yg0w-Bmrg44artqL6soq4aq1oqs-Bq5oss9BnzqjB706Y64ok81Buyg4sXxZw7g5lxBw7g5pxBuygix-B2qg4o1Bmrg4s1B70qyBr1qOgpxrDuqgix1Buygix9B1Kr1qO60oq8aqtoqs-Bq5ous1BnrqyB3yqLmzg2w-B7sqjB64ok4vBskntB2yg0w-Bmrg44a70qyBrtqL6soq4aq1oq8aq5oss9B64ouo1BnzqjBxZw7g5txBw7g55Kmr4o0Oqt4q4hBskntB2qwo0O6swq4hBivgr4askntBumoq4iB6soq4iBqtoq4jByugr4Rivgr4Zuqos0iBskntBmz4o0Piv4o0-Bq14q8hBs0l5B2ywo0Pyuwo0-B60wq8hBi3gr8apOhPtGtK1KlLvyqyBz56Smzg4sX64ws8Zq54s8R7sqjBrty0Br16kBg5w6Hmzg2w-B7sqjB64ok4vBqtoq4aoyGmrg44avyqyBz56Smzg4sX64ws8Zq54s8R7sqjBrty0Bq1om0-BgphrDuygix-B2qg4o1Bmrg4s1BopGuqgix1Buygix9BnrqyBmzg2w-B2qg44ar1qO7sqjB64ok4vBqtoq4aq5ous1BoyGmr4o0Oqt4q4hBs4m2Dumoq4iB6soq4iBqtoq4jBivgr4Zuqos0iB74y0Bq5os8ay5ws8Znzycnr6Sg4i6Hquoo1-Bumoq8iB60oq8iBq1oq8jBy2gr8Ri3gr8Zuyou0iBxOhPs4m5Dmr4o0Oqt4q4hBr56Y64os8ay54s8R3yyH3q6kBgwi6H2qwo0O6swq4hBivgr4a746kBq5os8ay5ws8ZnzyTnr6Yg4i6Hmr4s8hBq54s8hBy54s8iBiv4sw9Bmz4u4hBi34uw1Bs0l5B2qws8hB64ws8hBy5ws8jByuwsw9Bi7gt8a2ywu4hBy2wuw1BpWhXpOhPtGtKrtqL6soq4aq1oqs-Bq5oss9BnzqsBvyqOmrg2w-Bggz9Cuygix-Bmrg4sW70qyBr1qO6sok0-BgpxrDuqgix1Buygix9Br1qOrtqLr5om0-B6soq4a60oq8agpx5Hmr4o0Oqt4q4hBvqqLumgix1Buygix-Br1qO706S6sok0-Bq5om81BgpxrDumoq4iB6soq4iBqtoq4jBivgr4Zuqos0iBskntBmz4o0Piv4o0-Bq14q8hBvyqOumgix9Buqgix-Bskn2Dquoo1-Bumoq8iB60oq8iBq1oq8jBi3gr8Zuyou0iBskn2Duqos8iB64os8iBq5os8jBquosw9By6gt8Ri7gt8Zuyou4iBq2ouw1BxWhXxOhPtG1Kr1qOqtom0-B60oq8anrqyB3yqLmzg2w-B7sqjBskntB2yg0w-Bmrg44a70qyBrtqL6sok0-Bq1om0-BnzqjBxZw7g5jxBw7g5vK1Kr1qOqtom0-B60oq8anrqyB3yqLmzg2w-B7sqjBskntB2yg0w-Bmrg44a70qyBrtqL6sok0-Bq1om0-BnzqjBxZw7g5zKw7g53Kmr4o0Oqt4q4hB3yqL706Y2qg0w-B6sok0-Bmzg48aq1oq8aoxF2qwo0O6swq4hBivgr4anzqjBr16kBmrg2w-Bqtom0-B2yg48a60oq8aohHmz4o0Piv4o0-Bq14q8hBskn5D2ywo0Pyuwo0-B60wq8hBi3gr8askn5Dv4g88sB34gs9sBn5g89sB64oso9Bq5oss9By5wssPskn5Dvsotk6Bv0ovkyBv4wvkqBumg6o0Buqg8osBuyg-osBskn5Duygixfu0gi1fu4gi5f2yg0wf24g04f60ok0f64ok4fskntBuqgixeusgi1e2qg0we6sok0es0l5Bumgixd3mg0ssB3sg0s1B30g0s9Bs0l5B7mokssB7qoks0B7yoks8Bs0l5Bmzg2wXm5g24Xq1om0Xq5om4XskntBmrg2wWqtom0WtRm5g28yBq5om8yB9C6mokwd6qokwe6yokwf9E2mg00jB2sg00e20g00f9Iuqgi5jBusgi5rBu4gi5f9QlcpcxchdlapaxahblWpWxWhXlOpOxOhPtG1K5MtSr1qOu0oqs8B60oqt8B34qyBnzycz56S2yg080B74wssPgyxwHu0gi9sB2yg4o9Bmzg4s9Br1qsB34qjB74y0BoyD60oqo-B64oso9Br16kBz56Su0oqsX24wssPvyqyB3yy0Bnzg4o7Bggj1H2yg4o-B24g8o8Bz5yH64ws8Zv0y0Buygi9sB60oqo8Bq1oqs8BopGuyg4o9Bu0g6o8B1Kr1qO60oq8a34qyB2yg080B64wsk8By5wss8BoyG2yg4o-B24g8o8B70qyB74y0B7sok81Bq1oq8agph5HtG1K5MtSr1qOu0oqs8B60oqt8Bnzycz56S2yg48a24wss8B64w8s8Bw7g5xJu0gi9sB2yg4o9Bmzg4s9Br1qsB34qjBoyD60oqo-B64oso9Br16kBz56Su0oqsX24wssPshv4B2yg4o-B24g8o8Bz5yH64ws8Zs4m2Buyg4o9Bu0g6o8B1Kr1qO60oq8a5Mnzyc2yg48a1Y5YxZwn001sBwn001Jy5ws8Zshv4B64wsk8By5wss8Bw7g5htB64ok4vBshv4B2yg4o-B24g8o8B5MnzqjB5UpV5YxZwjry5sBs4m2By5ws8Zs4m2B5YxZwz0x9sBwjry5Jy5ws8Zs4m2B64ok81Bq1oq8axZwn00ltBwn00ptB60oqo-B64oso9BlTpVxZw7g59Js4m2Bshv4BpVxZwjryhKs4m2BxZwn00lKw7g5pK2qwo0O6swq4hBivgr4as4m2Bumoo4qB6soq4iByugr4Rivgr4Zshv4Bumg44qB2qg44qBqugrk-Byugro-Bivgrs-B5MtSr1qOu0oqs8B60oqt8B34qyBnzyc2yg080B64wsk8By5wss8BoyGu0gi9sB2yg4o9Bmzg4s9Br1qsB34qjB74y0BoyD60oqo-B64oso9BtS34qyBr1qO2yg080Bu0oqsXy5wssPoyGu0gi9sB2yg4o9Bmzg4s9BoyGmz4o0Piv4o0-Bq14q8hBs4m2B2ywo0Pyuwo0-B60wq8hBi3gr8as4m2Bquoo1-B60oqx-Bq1o6x-Bumgr8Ry2gr8Ri3gr8Zuygv0Ru0ovwRs4m2Bmugo1-B2ygo1-Bmzg41-By2gro-Bi3grs-Bs4m2Bmz4o4Py54s8iBiv4sw9Bi34uw1Bshv4Byuw8w9B64w8w9By5w8x9B2qgt8Ri7gt8ay2w-w1B2ygv4R24wvwRshv4Buyoo4X64os8iBquosw9By6gt8Ri7gt8Zq2ouw1Bshv4Bmug8w9Bq6gtk9Bi7gts9Bshv4Bq14q8xBy54s8qBivots8Bi3ovs0Bi7wvssBlapaxalWpWxWlOpOxOtG706Su0oqo7B6soqo-B64ouo1B3yy0Bnzyc3q6kB34g0w-Bvyg48aggj1Huyg4o9Bu0g6o8B1K746kB6soso9B24wsk7B60ouo1BnzqsBopG2yg4o-B24g8o8B70qyB74y0B7sok81Bgph5H2qwo0O6swq4hB746kB60ok81B24wsk7BvyqyBnzqjBvm6Sv0gix9B3yg4sXggj1Humoo4qB6soq4iByugr4R706S64ok81Bu0oqo7B3yy0Bnzyc3q6kB34g0w-Bvyg48aggj1Humg44qB2qg44qBqugrkzByugrozB5MnzqsBuyg4s9B2ygot9BtU74y0B60ok81B24wsk7BopG60oqo7B34qyB64wsk7Bw7g5hmB60oqo-B64oso9BtS34qyB2yg080Bv0y0BlTw7g5lmBw7g5pmBu0gi9sB2yg4o9Bmzg4s9BoyG2ywo0Pyuwo0-B60wq8hBs4m2Bquoo1-B60oqxfumgr8Ry2gr8Ruygv0Ru0ovwRs4m2Bmugo1-B2ygo1-Bmzg41-By2gro7Bs4m2B64w8wfyuw8w9B2qgt8Ry2w-w1B2ygv4R24wvwRshv4Buyoo4X64os8iBquosw9By6gt8Rq2ouw1Bshv4Bmug8w9Bq6gtk7Bshv4B6sotoPi9ot8ayuoto8B60ovoOy2ovo0Bs4m2Bi9ot8Zquotk8Bq6wvksBxc6sotk6B64wvkqBlaxahblWpWu0oq4nB60oq5nBq1o65nBxWhXlOxOhPtGz56S24wssPvyqyBnzqjB3yg4sXggj1Huygix9B34qyB3qqO3yg04nBmzg48aggj5HtGz56S24wssPnzqjBuyg4s9B2ygot9B3qqOw7g5hsBuygix9B3qqO2yg4o-B24g8o8BnzqjBxZw7g5lsBw7g5psB2qwo0Oivgr4atGz56S24wssPvyqyBnzqjB3yg4sXggj1Huygix9B34qyB2yg080By5wssPlTw7g5trBw7g5xrBumg44qB2qg44qByugroOivgrsOvyqO2yg4o9Bmzg4s9B34qjBz5yTgyx9Bmz4o0Piv4o0-BlOxOtGz5yT24wssPvyqyB2yg4o7B1Kw7g5tsBw7g5xsBuygix9B34qyB3qqO3yg04nBggj5H2qwo0OtGz5yT24wssPvyqyB2yg4o7BsrynCuygix9B34qyB2yg080By5wssPw7g5lrBumg44qB2qg44qByugroOvyqOz5yT2yg4o7B24wssPsjjtD2ywo0Pyuwo0-Bi3gr8asy20Bv0oq80B70oq90Br1o690By2wq8hBi34q8hBumgr8Ruyg-osBs4u4Dmugo1-B2ygo1-Bmzg41-By2gro-Bi3grs-B34qjB2qg04nBy5wssPpWu0oq4nB60oq5nBq1o65nBumgroPuyg-0iBzuqOorCv0oq80B70oq90Br1o690Bvmgrk6Bvyg-wVs4u4Dmz4o4Py54s8iBiv4sw9Bi34uw1B34qjB2qg8o8B2yg-o0BlWvmyHmug44qBuyg4o9Bq2oo8qBu0g6o8B60oq8yBq1oq8zBzuqOy2wo0-Bw7g5prBmugo1-By2gro7BpWu0oq4nB60oq5nBq1o65nBumgroPuyg-0iBzuqOobv0oq80B70oq90Br1o690Bvmgrk6Bvyg-wVskvjDy5w88jByuw8w9B2qgt8Ri7gt8ay2w-w1B2ygv4R24wvwRlWpWu0oq4nB60oq5nBq1o65nBvyqOumgix9Bmzg4sXj3qjBouCv0oq80B70oq90Br1o690Bi34q8hBumgr8Ruyg-osBnzqjBskvyDmzgo9rBmugo1-Bi3grsXotEmug8w9Bi7gtsPxa2qgtk6B24wvkiBlWuyg44vB2ygo5vBmzg45vBpWu0oq4nB60oq5nBq1o65nBxWhXxOhPtGz5yTw7g5lnBxZw7g5pnBw7g5tnBtGz5yTw7g5xmBxZw7g51mBw7g51Givgr4as0t4Div4o0-BxOtGz5yTw7g55mBxZw7g59mBw7g5hnBskvsDyuwo0-Bi3gr8asy20Bumoo8qBv0oq80B70oq90Br1o690By2wq8hBi34q8hBz5yTskv4Dvyg481B3ygo91Bnzg491By2wo0Pi34o0Pshn5Dy5w88jByuw8w9B3qgtoPy2w-w1B3ygvoO34wvoMskv4D7sot8Ryuoto8B70ov4Ry2ovo0B74wv0Rskv4Du0g64X24g88qBmuotk8Bq8otk8By8oto8Bi9ots8Bm2ovk0Bm6wvksBpaxahbpWxWhXpOxOhPtG1K5MnzqjBuyg4s9B2ygot9B70qyBr1qO74y0Bz5yHgxw3G60oqo-B64oso9BvyqyB3yy0Br16kBz56Snzg4o7Bggj1H2yg0w-B74y0Bz5yH6soso9BgyxnDuygix9B70qyBq1oq8a6soqo-B64ouo1B3qqOnzqjB3yy0Bgwi6HtG1K5MnzqjBuyg4s9B2ygot9Br1qOz5yH60oq8a64ws8Zw7g59H60oqo-B64oso9Br16kBz56StS1SlTw7g55pBw7g5pImzg48as4m2B2yg4o9Bmzg4s9Bw7g59pB2yg0w-Bz5yH64ws8Zs4m2Buygix9B1Kr1qO60oq8a5MnzqjB2yg48a5YxZwnh2hpBwnh2hIy5ws8Zw7g5lpB64ok4vB1SlTxZwnh2hqBwnh2lqBxZwnh2xqBwnh2tImzg48axZwnh2pqBwnh2tqB2yg0w-B5MnzqjB5UpV5YxZw7g5ppBs4m2By5ws8Zs4m2B5YxZwnh2xpBw7g5lIy5ws8Zs4m2B64ok81Bq1oq8axZwnh2tpBwnh21pB60oqo-B64oso9BlTpVxZw7g5xIs4m2BxZwnh21Iw7g55IpVxZw7g59Is4m2BxZwnh2hJw7g5lJ2qwo0O6swq4hBivgr4anzqjBuyg4s9B2ygot9B70qyB74y0Bgxw3Gumoo4qB6soq4iByugr4Rivgr4Znzycuyg4s9B2ygot9B70qyB74y0Bgxw3Gmz4o0Piv4o0-Bq14q8hBs4m2B2ywo0Pyuwo0-B60wq8hBi3gr8as4m2Bquoo1-Bumoq8iB60oq8iBq1oq8jBy2gr8Ri3gr8Zuyou0iBs4m2Bmz4o4Py54s8iBiv4sw9Bi34uw1BpWxWpO7sqjB60oqo-Byuwq4hB64oso9BvyqyB3yy0Bumgix9B2qg0w-BggjtHumoo4qB6soq4iByugr4Rs8ktD2ywo0Pyuwo0-B60wq8hBvyqyB74y0Bumgix9B6sok4vBruqjBskn7Cquoo1-Bumoq8iB60oq8iBq1oq8jBy2gr8Ruyou0iB7sqjB3yyH2qg0w-B64ok4vByuwq4hBozE2qws8hB64ws8hBy5ws8jByuwsw9Bi7gt8a2ywu4hBy2wuw1BpWhXpOhPtG706S6sok0-Bq1oq8anzqsBvyqOggz9Cuygix9B70qyBr1qO6sok0-BgpxrDtG706S6sok0-Bq1oq8anzqsBvyqOggz9Cuygix9Br1qO60oq8a5MnzqjBw7g51oBlTw7g55oBw7g59oBumoo4qB6soq4iBivgr4Znzyc706Suyg4sXq1oq8ao5Bmz4o0Piv4o0-Bq14q8hBvyqO7sycumgix9B60ok0-Bquoq4iBorCquoo1-Bumoq8iB60oq8iBq1oq8jBi3gr8Zuyou0iBhP5MnzqsBw7g2znBlTw7g23nBw7g27nBskn2Duyoo4X64os8iBquosw9By6gt8Ri7gt8Zq2ouw1BxWhXxOhP70qyB3yy0B2qg0w-B6sok0-Bmzg48aq1oq8aoxFtG1Kr1qO60oq8az56SsxtsD2yg0w-Bz5yH5MnzqjB5UpVwrq49nBs0ltDq1oq8aw7g5poB60ok0-BlTpVw-gt7Gshv4BpVwuqs_Gw7g5xH1Kr1qO60oq8asxtsD2yg0w-B5MnzqjB5UpVxZwrq4hoBwrq4loBs0ltDq1oq8axZw7g5toBw7g5xoB60ok0-BlTpVxZw-gtjHw-gtnHshv4BpVxZwuqsrHwuqsvHxZw7g51Hw7g55H2qwo0O6swq4hBivgr4a70qyBnzqjB3yy0Br16kBggzrDmz4o0Piv4o0-Bq14q8hB70qyB3yy0B2qg0w-B6sok0-BzuqOskntD2ywo0Pyuwo0-B60wq8hBi3gr8ajvqyBskn5Duygixfu0gi1f2yg0wf24g04f60ok0f64ok4flcpcxchdlapaxahblWpWxWhXlOpOxOhPtGz5yHsuyT1Kr1qOsxtsB5MnzqjBpVxZwsru4Vs4m2Bs0ltBlTpVxZwm-k9Vs4m2Bshv4BpVxZw4-pgWs4m2BxZwx1zkWw7g5pWs0ltB2qwo0O6swq4hBivgr4anzqjBr16kBs0ltBumoo4qB6soq4iByugr4Rivgr4Znzycz56Ss0ltBumg44qB2qg44qBqugrk-Byugro-Bivgrs-Br1qOz5yHs0ltBmz4o0Piv4o0-Bq14q8hBs4m2Byuwo0-Bi3gr8as4m2Bumoo8qBquoo0-Bq1oq8jBy2gr8Ri3gr8Zz5yHs4m2Bumg48qBmzg48rBmug40-Bq2grk-By2gro-Bi3grs-Bz56Ss4m2Bmz4o4Py54s8iBiv4sw9Bi34uw1Bs0ltB2qwo8xBy5ws8jByuwsw9Bi7gt8ay2wuw1Bshv4Bquosw9By6gt8Ri7gt8Zq2ouw1Bshv4B2qg44Xmzg48zBmug8w9Bq6gtk9By6gto9Bi7gts9Bm2g-w1Bshv4Bq14q8xBy54s8qBivots8Bi3ovs0Bi7wvssBs0ltB6swq4Py5ws8rBi9ot8ayuoto8By2ovo0By6wvosBs4m2B6soq4Xq1oq8zBy8ot8Ri9ot8Zquotk8Bq2ovk0Bq6wvksBlaxahblWxWhXnzqjBlOxO3qqOhPtGz5yHw7g5tVxZw7g5xVw7g51Vs0ltB2qwo0Oivgr4as0ltBumg44qB2qg44qByugroOivgrsOo5Bmz4o0Piv4o0-BlOxO3qqOtGz5yTsuyTxZwx1zkVw7g5pV2qwo0OsuyTumg44qB2qg44qByugroOo5Byuwo0-Bi3gr8a3qqOnzqjBmug44qBsy20Bumg48qBmzg48rBmug40-By2groPi3grsPotEmz4o4Py54s8iBiv4sw9Bi34uw1BotE2qwo8xBy5ws8jByuwsw9Bi7gt8ay2wuw1Bo5B2qg44Xmzg48zBmug8w9By6gtoPi7gtsPm2g-w1BxWhXxOhPtGz5yTw7g5hTxZw7g5lTw7g5pTs0ltBivgr4as0ltBiv4o0-BxOtGz5yTw7g51SxZw7g55Sw7g59StGz5yTsuyTxZwx9muSw7oszSyuwo0-Bi3gr8asy20Bmuotk8Bq8otk8By8oto8Bi9ots8Bm2ovk0Bm6wvksBpaxahbpWxWhXpOxOhPtGz5yH1Kr1qO5MnzqjBs0ltBlTw7g59Es0ltBs4m2B1Kr1qO5MnzqjBs0ltBlTxZwth-4Uwth-gFs0ltB5MnzqjBpVxZw7g5pFs4m2Bs0ltBlTpVxZw2hn9Us4m2BxZw5h7gVw2hnlFpVxZw2hntFs4m2BxZwth-wFw7g51Fs0ltB2qwo0O6swq4hBivgr4anzqjBr16kBs0ltBumoo4qB6soq4iByugr4Rivgr4Znzycz56Ss0ltBmz4o0Piv4o0-Bq14q8hBs4m2Byuwo0-Bi3gr8as4m2Bumoo8qBquoo0-Bq1oq8jBy2gr8Ri3gr8Zz5yH3q6kByuwo0Os4m2Bmz4o4Py54s8iBiv4sw9Bi34uw1Bs0ltB2qwo8xBy5ws8jByuwsw9Bi7gt8ay2wuw1BpWr1qOvm6Squoo4qBi34q8hBhP5MnzqjBw7g5tUlTw7g5xUw7g51Us8knBumoo8qBquoo0-Bq1oq8jBi3gr8ZhP5MnzqsBw7g5tTlTw7g5xTw7g5tBs8knBquosw9By6gt8Ri7gt8Zq2ouw1BxWhXxOhPtGz5yH1Kr1qOsxtsB5MnzqjBpVwrq45Ds0ltBlTpVw-gthUshv4BpVwuqs9Dw7g5hE1Kr1qOsxtsB5MnzqjBpVxZwrq4lEwrq4pEs0ltBlTpVxZw-gtlUw-gtpUshv4BpVxZwuqstEwuqsxExZw7g51Ew7g55Es0ltB2qwo0O6swq4hBivgr4anzqjBr16kBs0ltBmz4o0Piv4o0-Bq14q8hBxO3qqO7syctGz5yHw7g51TxZw7g55Tw7g59T2qwo0O6swq4hBtGz5yTw7gtzBxZw7gt3Bw7gt7Byuwo0-Bi3gr8ahPtGz5yH1Kr1qO5MnzqjBw7g5xCshv4Bs4m2B1Kr1qO5MnzqjBxZwn001Cwn005Cshv4B5MnzqjBpVxZwjry9Cs4m2BxZwz0xhDwjrylDlTpVxZw7g5pDs4m2Bshv4BpVxZwjrytDs4m2BxZwn00xDw7g51DtGz5yHsuyT1Kr1qOsxtsB5MnzqjBpVxZwsru-Bs4m2Bs0ltBlTpVxZwm-kjCs4m2Bshv4BpVxZw4-pmCs4m2BxZwx1zqCw7g5vCvqgit0Bvsgit1Bv4git-B2qg0we6sok0es4m2Bumgixd3mg0ssB3sg0s1B30g0s9Bs0l5B7mokssB7qoks0B7yoks8Bs0l5Bv4git-Bmzg2wXn5g2o-Bq1om0Xr5omo-Bs4m2Bnng2osBntg2o1Bn1g2o9Bshv4BrnomosBrromo0Brzomo8Bs4m5B30g0s9Bn1g2o9Bz1wmk9By5wm4PskntB3sg0s1Bntg2o1Bztwmk1Bshv4BznwmksBzrwmk0Bzzwmk8B1F1J1RtDmng2wVmrg2wWmzg2wXqnomwVqromwWqzomwXtFtJtR9C2mg0wd2qg0we2yg0wf6mokwd6qokwe6yokwf9E9I9Qlcpcxchdlapaxay5wss8Bi74swXlWpWxWy1wqs8Bi34qwXlOpOxOytwqs0Biv4qwWtGtKtM1M746hB706S7sok81Bqtoq4au0oqo8Bq1oqt8Bgph5Hmtg64a20g6o-B6swqkzB24g8o9BotE2sg6o0Bmtg6s0Bu0g6o-B6soqo0Bqtoqs0Bu4g8o9B34qjBn5qL30yTn1yH746hBr56J706Sr16Ggwy3Gusgi5sBuyg4o-Bu4g8o8Bskn2Buqg4o1Buyg4o9Busg6o0Bu0g6o8B1M746hBu4oso8Bq5ost8B6soso9B24wsk7B60ouo1BopGmtg64a20g6o-B6swqkzB24g8o9B70qyBotEztwqwe2swqs-B6sw6s-Bjv4qo0Bmt4qo-Bqt46o-BskntB6soqx-Bqto6x-Bumgr4Ryugr4Rivgr4ZytwsssBuqgt0RusotwRskntB2sgqx-Bmtg6x-Byugro-Bivgrs-BytwsssBskntByuwo0-Bytwqs0Bz1wqwf20wqs-B60w6s-Biv4qwWj34qo8Bm14qo-Bq146o-Bskn2Bquoo1-B60oqx-Bq1o6x-Bumgr8Ry2gr8Ri3gr8Zy1wussBuygv0Ru0ovwRskn2Bmugo1-B20gqx-Bm1g6x-By2gro-Bi3grs-By1wussBskn2Bz5wswfytwss9B24wss9B64w8s9Byuwsw9Biv4swVj74so8Bm54so9Bq548o9By1wus1By2wuw1Bi34uwVsh30Dquosx9B64osx9Bq5o8x9Buqgt8Ry6gt8Ri7gt8Zq2oux1By5wus0Buygv4Ru4wvwRshn5Bmugsx9B24gsx9Bm5g8x9By6gto9Bi7gts9Bm2gux1By5wus0BpauqgtoPuygvoOu4wvoMpWxWy1wqs8Bi34qwXpOxOytwqs0Biv4qwWtGtM1M746hB706S7sok81Bqtoq4au0oqo8Bq1oqt8Bgph5H20g00-Bmtg64a6swqkzB74yxBouCu0gi1-B2sg6o0Bmtg6s0B6soqo0Bqtoqs0B30yTn1yH746hBr56J706Sr16Ggxw3Gusgi1mBu0gi1nB1M746hBq5os8a6soso9B60ouo1Bn1yNnt6Jg4y6H20g00-Bmtg64a6swqkzB74yxBr56J60ok81BgxxrDztwqwe2swqs-B6sw6s-Bjv4qo0Bmt4qo-Bqt46o-B746hBr56J60ok81Bq1om81BgxxrDumoo4qBusoqw-B6soqx-Bqto6x-Byugr4Rivgr4ZytwsssBskntByuwo0-Bytwqs0Bz1wqwf20wqs-B60w6s-Biv4qwWj34qo8Bm14qo-Bq146o-B74yxBr5yN6sok4vBqtom4vBgxxrDumoo8qBquoo0-Bu0oqw-B60oqx-Bq1o6x-By2gr8Ri3gr8Zy1wussBxOytwqs0Biv4qwWtM1M746hB6sok4vBq5os8an1yN30yTnt6Jg4y6H20g00-Bmtg64a6swqkzB74yxBouC2sg6o0Bmtg6s0B6soqo0Bqtoqs0B30yTn1yH746hBr56JgozrDztwqwe2swqs-B6sw6s-Bjv4qo0Bmt4qo-Bqt46o-B30yTn1yH746hBr56JgozrDquosx9B64osx9Bq5o8x9Bvqgtk6Bq2oux1BvygvkyBv4wvkiBumg4o1Busg8osBu0g-osBshn5Ds0l5Bi9hBlapaxay5wss8Bi74swX24wv0a64w_0alWpWxWy1wqs8Bi34qwX20wu4rB60w-4rBlOpOxOytwqs0B2swq8zB6sw68zBiv4qwWtGtKtMlNr56Jr16Grtom81Bu0oqsXgpx5Hm1g6s-Bqt4qkyBm5g8s9BotBmtg6sWu0g6o-BqtoqsWu4g8o9Bn5qLn1yHr56Jr16Gg4y3Gusgi5sBuyg4o-Bu4g8o8Bskn2Buqg4o1Buyg4o9Busg6o0Bu0g6o8BlNr56Ju4ossXqtoss9Bm54sk6Bq1ous1Bo5Bm1g6s-Bqt4qkyBm5g8s9Br1qOotBztwqwe3swq4f7sw64fjv4qo0Bmt4qo-Bqt46o-Busg8orBskntB6soqx-Bqto6x-B2swq8xBytwq4fyuwq4nBiv4qwWumgr4Ruqgt0RusotwRskntB2sgqx-Bmtg6x-B6swq4Pytwq4fyuwq4nBiv4qwWskntByuwo0-Bytwqs0Bz1wqwf30wq8zB70w68zBiv4qwWj34qo8Bm14qo-Bq146o-B2sws8rB6sw88rBu0g-orBskn2Bquoo1-B60oqx-Bq1o6x-Bumgr8Ry2gr8Ri3gr8Zy1wussB20wu4pBuygv0Ru0ovwRskn2Bmugo1-B20gqx-Bm1g6x-By2gro-Bi3grs-By1wussB60wu0Oskn2Bz5wswfj74so8Byt4so9Bm54so9Bq548o9Biv4sw9ByugtorB2sot8a6so98ay14uo1Bi34uw1By2gvorB20ov4a60o_4a34wvorB74w_orBu4g8o7Bsk30Dquosx9B64osx9Bq5o8x9Buqgt8Ry6gt8Ri7gt8Zq2oux1By5wus0Buygv4Ru4wvwR24wv0Rshn5Bmugsx9B24gsx9Bm5g8x9By6gto9Bi7gts9Bm2gux1By5wus0B64wvoNpauqgtoPuygvoOu4wvoMpWxWy1wqs8Bi34qwX20wu4rB60w-4rBpOxOytwqs0B2swq8zB6sw68zBiv4qwWtGtMlNr56Jr16Grtom81Bu0oqsXgpx5Hm1g20-Bqt4qkyBr5yNoeu0gi1-Bmtg6sWqtoqsWn1yHr56Jr16Gg5w3Gusgi1mBu0gi1nBlNr56Jqtoss9Bq1ous1BlVwri2zxBskntBm1g20-Bqt4qkyBr5yNq1om81Bwri23xBztwqwe3swq4f7sw64fjv4qo0Bmt4qo-Bqt46o-Busg8orBr56Jq1om81Bvm6Gu0gi1nBskntBumoo4qBusoqw-B6soqx-Bqto6x-B2swq8xBytwq4fyuwq4nBiv4qwWskntByuwo0-Bytwqs0Bz1wqwf30wq8zB70w68zBiv4qwWj34qo8Bm14qo-Bq146o-B2sws8rB6sw88rBu0g-orBr5yNqtom4vBs420Dumoo8qBquoo0-Bu0oqw-B60oqx-Bq1o6x-By2gr8Ri3gr8Zy1wussB20wu4pBxOytwqs0B2swq8zB6sw68zBiv4qwWtMlNr56Jqtom4vBn1yHwri2_qBm1g20-Bqt4qkyBr5yNoemtg6sWqtoqsWn1yHr56Jwri2jrBztwqwe3swq4f7sw64fjv4qo0Bmt4qo-Bqt46o-Busg8orBn1yHr56Js800Dq5os9jBquosx9Bvqgtk6Bq2oux1BvygvkyBv4wvkiBumg4o1Busg8osBu0g-osBshn5Dshn5Bpcxchdlau4wvwN24wvwVm5wvwdpaxay5wss8Bi74swXlWu0g-4sB20gu5sBm1g-5sBpWxWy1wqs8Bi34qwXlOusg680B2sgq90Bmtg690BpOxOytwqs0Biv4qwWtG7syTrtyH706Sr16G74ok0-Br5om0-BgphrDuqgix1Buygix9B70qyBr1qO7sqjBrtqL74yxBr5yNgphrD6swq4hBztwqweqt4q4Rjv4qo0BvqqjBvmyTgok2Gumoq4iB6soq4iBqtoq4jByugr4Rivgr4Zuqos0iBytwsssB746hBr56J706Sr16Ggxw3Gvsg64nB3sgq5nBntg65nB6soqo-Bqtoqs-BytwqsOyuwqwOiv4qwOskntByuwo0-Bytwqs0B60wq8hBz1wqwfiv4qwWq14q8Rj34qo8BvyqyBumgix9Buqgix-Bskn2Bquoo1-Bumoq8iB60oq8iBq1oq8jBy2gr8Ri3gr8Zuyou0iBy1wussB7syTrtyH64ok4vBq5om4vBvsoq4agphxGmugo1-Bv0g680B30gq90Bn1g690Busoqo-B60oqo-Bq1oqs-By1wqsPy2wqwP2swqk-Bi34qwPmt4qk-Bskn2B64ws8hBz5wswfytwss9Byuwsw9Biv4swVq54s8Rj74so8By1wus1By2wuw1Bi34uwVsh30Duqos8iB64os8iBq5os8jBquosw9By6gt8Ri7gt8Zuyou4iBq2ouw1By5wus0BlWu0g-4sB20gu5sBm1g-5sBxWy1wqs8Bi34qwX7sqjBrtqL60ok0-Bq1om0-Bvsoq4agphxGyuwo0-Bytwqs0B60wq8hBz1wqwfiv4qwWq14q8Rj34qo8BopGumg48qBmug40-Bv0g680B30gq90Bn1g690B60oqo8Bq1oqs8Busoqo-By1wqsPy2wqwP2swqk-Bi34qwPmt4qk-B7sqjBrtqLorCmugto9By6gto9Bi7gts9BusotwP2sotwXmtotwfy5wus0Bm2gvo1Bu0ovwO20ovwWm1ovwev4wvksB34wvosBn5wvssB64oso9Bq5oss9Bpauqoso8Buyouo0BpWxWz16Jytwm0-Byuwqwe60wq8ZgqxxHyuwo0-Bytwqs0B60wq8hBz1wqwfiv4qwWq14q8Rj34qo8BomGumoo8qBquoo0-B60oq8iBq1oq8jBy2gr8Ri3gr8Zy1wussB7syTrtyHonEvqoswXquosx9BvyouwWq2oux1Bumgix1B7syTrtyH706Sr16Ggxw6HntotsPn1ovsOn5wvsNskn5Di9hB3sotoP30ovoO34wvoNskn5Dvsotk8Bv0ovk0Bv4wvksBskn5Duygixfu0gi1fu4gi5f20g00f24g04f60ok0f64ok4fskntBuqgixeusgi1e2sg00e6sok0eskn2Bumgixds0l5By8hB3mg0ssB3qg0s0B3yg0s8B7mokssB7qoks0B7yoks8Bzuwqs0Bz2wqs8Bz6wss8Bs0l5Bm1g20Xm5g24Xq1om0Xq5om4XskntBmtg20Wqtom0Wskn2BtJmtg24qBqtom4qBtRm1g28qBq1om8qB9C2mg0wd2qg0we2yg0wf6mokwd6qokwe6yokwf9Eumgi1jBusgi1eu0gi1f9I9Qlcpcxchdlapaxay5wss8Bi74swXlWpWxWy1wqs8Bi34qwXlOpOxOytwqs0Biv4qwWtKn5qLr56Ju4g8s8B24gst8B64os8agzxoHuyg4o-Bu4g8o8Bn5qOr5yN24g88a64os8agzxoHztwqwe2swqs-B6sw6s-Bjv4qo0B30yT706S24g081B64ok81BgqxsHuqoo0W6soq4iByugr4Rivgr4ZytwsssBr56Ju4oss8B64ost8Bm54sk6BvyqO3s6hB20g6o-B24g8o9BskntBuqg40W2sg64iBqugrk-Byugro-Bivgrs-BytwsssBn5qLu4g8s8B24gst8Bq54sk6B7sqjBvyyN60oqo-B64oso9BskntByuwo0-Bytwqs0Bz1wqwf20wqs-B60w6s-Biv4qwWj34qo8Bsy20Duyoo0Xquoo0-B60oq8iBy2gr8Ri3gr8Zy1wussBshn5Buyg40Xmug40-B20g68iBq2grk-By2gro-Bi3grs-By1wussBpOxOytwqs0Biv4qwWn5qOu4g8s8B24gst8Bq54sk6B70qyBvq6J6soqo-B64ouo1B1Mwns4twBwns4xwBztwqwe2swqs-B6sw6s-Bjv4qo0B706S64ok81Bvq6hBu4gi5nBsz00Duqoo0W6soq4iByugr4Rivgr4ZytwsssBn5qOr56Ju4g8s8B24gst8B64os8agzxoHz5wswfytwss9B24wss9B64w8s9Byuwsw9Biv4swVj74so8Bm54so9Bq548o9By1wus1By2wuw1Bi34uwVsh30Dquosx9B64osx9Bq5o8x9Buqgt8Ry6gt8Ri7gt8Zq2oux1By5wus0Buygv4Ru4wvwRshn5Bmugsx9B24gsx9Bm5g8x9By6gto9Bi7gts9Bm2gux1By5wus0BpauqgtoPuygvoOu4wvoMpWxWy1wqs8Bi34qwXr56J64os8a3s6hB20g00-B6swqk-Bytwqs-Byuwqw-Biv4qwWomGyuwo0-Bytwqs0Bz1wqwf20wqs-B60w6s-Biv4qwWj34qo8B74yxBr5yN3s6S6sok4vBgxxrDquoo0-B60oq8iBy2gr8Ri3gr8Zy1wussBr56J64os8a3s6hB20g00-B6swqk-Bytwqs-Byuwqw-Biv4qwWomGquosx9B64osx9Bq5o8x9Bvqgtk6Bq2oux1BvygvkyBv4wvkiBshn5DytotsXivots8By1ovsWi3ovs0Byuwqwey2wqwflapaxay5wss8Bi74swXm54s0Xq5480XlWpWlOpOtK1M746hB706S7sok81Bgph5H20g6o-B6swqkzB24g8o9BotEuyg4o-Bu4g8o8B1M706S6soqo-B20wqk7B64ouo1BomG20g6o-B6swqkzB24g8o9B70qyB74yxBouCuqoo0W6soq4iBskntBuqg40W2sg64iBqugrkyBskntBuyoo0Xquoo0-B60oq8iBshn5Buyg40Xmug40-B20g68iBq2grk6BpOtK1M746hB706S7sok81Bgph5H24g04vB6swqkzB70qyBotEu4gi5nB1M706S6soqo-B64ouo1B1Ywns4hwBwns4lwB24g04vB6swqkzB70qyB64ok81Bwns4pwBuqoo0W6soq4iB1M746hB706Sgxw3G24g04vB70qyB64ok81BtYwtknrJwtknvJz5wswf24wss9B64w8s9Bj74so8Bn54s8qBr5488qBu4g-sWsk_kDquosx9B64osx9Bq5o8x9Bm54s0Py54s8qBi74s8sBuqgt8Ry6gt8Rq2oux1Buygv4Ru4wvwRshn5Bmugsx9B24gsx9Bm5g8x9Bq54s8pBy54s8qBi74s8sBy6gto7Bm2gux1BpauqgtoPuygvoOu4wvoMpWpO1M746hB706S7sok81Bgph5H20g00-B6swqkzB74yxBouC6soq4iBskntBquoo0-B60oq8iB1M746hB6sok4vB30yTwrin_lB20g00-B6swqkzB74yxBouC64osxfquosx9Bvqgtk6Bq2oux1BvygvkyBv4wvkiBshn5Di9hBlapaxay5wss8Bi74swX24wv0a64w_0alWpWxWy1wqs8Bi34qwX20wu4rB60w-4rBlOpOxOytwqs0B2swq8zB6sw68zBiv4qwWtKn5qLr56Ju4g8sXgzxoHuyg4o-Bu4g8o8Bn5qOr5yNgzxoHztwqwe3swq4f7sw64fjv4qo0BskntBuqoo0W6soq4iB2swq8xBytwq4fyuwq4nBiv4qwWr56Ju4ossXm54sk6BvyqOskntBuqg40W2sg64iB6swq4Pytwq4fyuwq4nBiv4qwWqugrkyBn5qLu4g8sXq54sk6BvyyNskntByuRytwqs0Bz1wqwf30wq8zB70w68zBiv4qwWj34qo8B2sws8rB6sw88rBs420Duyoo0Xquoo0-B60oq8iBy2gr8Ri3gr8Zy1wussB20wu4pBshn5Buyg40Xmug40-B20g68iBq2grk-By2gro-Bi3grs-By1wussB60wu0OpOxOytwqs0B2swq8zB6sw68zBiv4qwWn5qOu4g8sXq54sk6Bvq6Jwns45vBztwqwe3swq4f7sw64fjv4qo0Bs800Duqoo0W6soq4iB2swq8xBytwq4fyuwq4nBiv4qwWn5qOr56Ju4g8sXgzxoHz5wswfj74so8Byt4so9Bm54so9Bq548o9Biv4sw9ByugtorB2sot8a6so98ay14uo1Bi34uw1By2gvorB20ov4a60o_4a34wvorB74w_orBu4g8o7Bsk30Dquosx9B64osx9Bq5o8x9Buqgt8Ry6gt8Ri7gt8Zq2oux1By5wus0Buygv4Ru4wvwR24wv0Rshn5Bmugsx9B24gsx9Bm5g8x9By6gto9Bi7gts9Bm2gux1By5wus0B64wvoNpauqgtoPuygvoOu4wvoMpWxWy1wqs8Bi34qwX20wu4rB60w-4rBr56JpOxOytwqs0B2swq8zB6sw68zBiv4qwWwnss9vBztwqwe3swq4f7sw64fjv4qo0BskntB6soq4iB2swq8xBytwq4fyuwq4nBiv4qwWskntByuRytwqs0Bz1wqwf30wq8zB70w68zBiv4qwWj34qo8B2sws8rB6sw88rBr5yNs420Dquoo0-B60oq8iBy2gr8Ri3gr8Zy1wussB20wu4pBr56JxOytwqs0B2swq8zB6sw68zBiv4qwWw7w0vmBztwqwe3swq4f7sw64fjv4qo0Bs800Dq5os9jBquosx9Bvqgtk6Bq2oux1BvygvkyBv4wvkiBshn5Di9ot8Zquotk8Bq2ovk0Bshn5Bmuotk8Bq8otk8Bi9ots8Bm2ovk0Bxc2sotk6B20ovkyBlau4g80nB24gs1nBm5g81nBpaxay5wss8Bi74swXpW706S6soqo-By1wq8Zy2wq8hBi34qwX64ouo1BruyTvq6hBuygix-Bghx6Cuyoo0Xquoo0-B60oq8iBy2gr8Ri3gr8Zy1wussBvqqL7syT64ok4vBytwq4Zyuwq4hBiv4qwWomG64ws8hBz5wswfytwss9Byuwsw9Biv4swVq54s8Rj74so8By1wus1By2wuw1Bi34uwVvyyxBvq6hBgok6Huqos8iB64os8iBq5os8jBquosw9By6gt8Ri7gt8Zuyou4iBq2ouw1By5wus0B7syT706Sgxw6Hv4g88sB34gs9sBn5g89sB64oso9Bq5oss9By5wssPy6wswPi74swPpauqoso8Buyouo0BpW706S6sok0-By1wq8Zy2wq8hBi34qwXruyTonEquoo0-B60oq8iBy2gr8Ri3gr8Zy1wussB7syTonEvqoswXquosx9BvyouwWq2oux1B7syT706Sgxw6H3sotoP30ovoO34wvoNskn5Duygixfu4gi5f20g00f24g04f60ok0f64ok4fskntBuqgixe2sg00e6sok0e9Qu4gi9zB24g08zB64ok8zBlcpcxchdlapaxay5wss8Bi74swXlWpWxWy1wqs8Bi34qwXlOr56J706S20wqk7Bm54sk6BruqLyugr4Rivgr4ZytwsssBvyqOshn5Bqugrk-Byugro-Bivgrs-BytwsssBn5qL30yT60wqk7Bq54sk6BvyqyBwxtytGyuwo0-Bytwqs0Bz1wqwf20wqs-B60w6s-Biv4qwWj34qo8BvyqyBruyTnu6SgsxoGuyoo0Xquoo0-B60oq8iBy2gr8Ri3gr8Zy1wussBn5qL30yTq54sk6Bnu6JyugroOivgrsOytwsssBo2Buyg40Xmug40-B20g68iBq2grk-By2gro-Bi3grs-By1wussBr56J706Sm54sk6BruqLyugr4Rivgr4ZytwsssBo5Bz5wswfytwss9Byuwsw9Biv4swVj74so8Bm54so9Bq548o9By1wus1By2wuw1Bi34uwVruqLnu6Jm2g40-Bq2oo0-BgsxoGuyoo4Xq5os8jBquosw9By6gt8Ri7gt8Zq2ouw1By5wus0Bshn5Buyg44Xm5g88jBmug8w9Bq6gtk9By6gto9Bi7gts9Bm2g-w1By5wus0BpW706S20wqk-By1w6s-By2w6w-Bi34qwXruyTr56Jyugr4Rivgr4ZytwsssBomGquoo0-B60oq8iBy2gr8Ri3gr8Zy1wussB30yTr56JxOytwqs0Biv4qwWwxty5lBztwqwejv4qo0Bsz00DytotsXivots8By1ovsWi3ovs0Byuwqwey2wqwfs0l2Bi9hBytoto7Byuoto8By5wvorBy6wvosBiv4qwWi74swXlapalWpWxWy1wqs8B20wq4f60w64fi34qwXlOr56Jm54sk6BvyqOruqLshn5BqugrkyBn5qLq54sk6BvyyNwxtyhlBz1wqwf30wq8zB70w68zBj34qo8Bs420Duyoo0Xquoo0-B60oq8iB20wq4Py1wq8zBy2wq80Bi34qwXn5qLr5yNgzxoHuyg40Xmug40-B20g68iB60wq8xBy1wq8zBy2wq80Bi34qwXq2grk6Bn5qOr56JgzxoHuyoo4Xq5os8jBquosw9Bq2ouw1Bn5qOshn5Buyg44Xm5g88jBmug8w9Bq6gtk6Bm2g-w1Br5yNpWxWy1wqs8B20wq4f60w64fi34qwXpOwxtytlBwxtyllBz1wqwf30wq8zB70w68zBj34qo8Bs420Dquoo0-B60oq8iB20wq4Py1wq8zBy2wq80Bi34qwXwxtyplB60oq8yBq5os8rBy8ot8Ri9ot8Zquotk8Bq2ovk0Bq6wvksBshn5B20g68yBm5g88rBmuotk8Bq8otk8By8oto8Bi9ots8Bm2ovk0Bm6wvksBpaxay5wss8Bi74swXruyTq2oo0-Byugr4Rivgr4ZytwsssBvyqO706Sy1wq8Zy2wq8hBi34qwXr56JwxtyxGz5wswfytwss9Byuwsw9Biv4swVq54s8Rj74so8By1wus1By2wuw1Bi34uwVruqLvyyxBonBuyoo4Xq5os8jBquosw9By6gt8Ri7gt8Zq2ouw1By5wus0BouCuygixfv4git-B20g00f34g0s-B60ok0f74oks-Bs0l2BvmgitsBvsgit1Bv0git9B9I2sg04rB6sok4rB9Q20g08rB60ok8rBlcu4g8o9Bq8os8qBxchdlapaxay5wss8Bi74swXlWuyg4o9Bq2oo8qBxWy1wqs8Bi34qwXlOuqg4o1Bquoo4qB34qjBn5qL746hBr56JgwzrDvqg44qBruooo1Byugro-Bivgrs-BytwsssB34qyBn5qO74yxBr5yNgwzrDyuwo0-Bytwqs0Bz1wqwfiv4qwWj34qo8B34qyBn5qO74yxBr5yNgwzrDvyg48qBuqg4o-Bmugo1-Bquoo4qBr2ooo9By2gro-Bi3grs-By1wussB34qjBn5qL746hBr56JgwzrDz5wswfytwss9B24wss9B64w8s9Byuwsw9Biv4swVj74so8Bm54so9Bq548o9By1wus1By2wuw1Bi34uwVsh30Duqos8iB64os8iBq5os8jBquosw9By6gt8Ri7gt8ZmuotoMuyou4iBq2ouw1By5wus0Bm2ovoMshn5Bq6pBuqg88iB24g88iBm5g88jBmug8w9BquoswVy6gtoPi7gtsPuyg-4iBm2g-w1Bq2ouwVy5wus0Bsuq4BytotsXivots8By1ovsWi3ovs0Byuwqwey2wqwfs0l5Bi9hBytoto7Byuoto8By1ovozBy2ovo0Biv4qwWi34qwXlapaxay5wss8B24ws0f64w80fi74swXlWuyg4o9Bq2oo8qBn5qOr5yNgzxoHvyg48qBuqg4o-Bmugo1-Bquoo4qBr2ooo9Bn5qLr56JgzxoHz5wswf34ws8rB74w88rBj74so8Bm54so9Bq548o9Bsk30Duqos8iB64os8iBq5os8jBquosw9B24ws0Py5ws8rBy6ws8sBi74swXmuotoMuyou4iBq2ouw1Bm2ovoMn5qOshn5Bq6pBuqg88iB24g88iBm5g88jBmug8w9BquoswV64ws8pBy5ws8rBy6ws8sBi74swXuyg-4iBm2g-w1Bq2ouwVr5yNwnss1vBv4g88qBr8oso9Bmuoto8By8oto8Bquo9o8Bi9ots8Bm2ovo0Bq2o_o0Buqg4o1Buyg4o9Bskn5Duygixfu4gi5f30g0s9B24g04f70oks9B64ok4fm2g48qBq2oo8qBm8gq5fq8oq5fskntBuqgixe3sg0s1B7soks1Bmug44qBquoo4qBs0l5By8hB3mg0ssB3qg0s0B3yg0s8B7mokssB7qoks0B7yoks8Bzuwqs0Bz2wqs8Bz6wss8Bs0l5Bv0git9Bn1g2o9Bm5g24Xr1omo9Bq5om4XskntBvsgit1Bntg2o1Brtomo1Bsyu4B-ihBi9hB2mg0wd2qg0we2yg0wf6mokwd6qokwe6yokwfnng2osBnrg2o0Bnzg2o8BrnomosBrromo0Brzomo8Bjv4qo0Bj34qo8Bj74so8BtFumgixdtJuqgixetRuygixf9E9I9Qlcpcxclam5g8s8Bpaq5oss8Bxay5wss8BlWm1g6s8BpWq1oqs8BxWy1wqs8BlOnt6JgozxGntg6weusg6s-B2sgqt-Bqt4qk-Byt4qo-Bqugrk-Byugro-Bo5Byuwo0-Bytwqs0Bz1wqwf20wqs-B60w6s-Bo5Bquoo0-Bqtoqs0Br1oqwfu0oqs-B60oqt-By14q8Ry2gr8RotBmug40-Bmtg6s0Bn1g6wfu0g6s-B20gqt-Bq14qk-By14qo-Bq2grk-By2gro-BonBz5wswfytwss9B24wss9B64w8s9Byuwsw9By1wus1By2wuw1Bs4m5Br5oswfqtoss9Bu4oss9B64ost9Bquosw9By54s8Ry6gt8Rq1ous1Bq2ouw1Bshn5Bn5g8wfmtg8s9Bu4g8s9B24gst9Bmug8w9Bq54sk9By54so9Bq6gtk9By6gto9Bm1g-s1Bm2g-w1Bshn5Ds4m5Bshn5Bpcxclam5g8s8Bu4wvsN24wvsVpaq5oss8Bxay5wss8BlWm1g6s8Bu0g-4rB20gu5rBpWq1oqs8BxWy1wqs8BlOnt6JgozxGntg6wevsg64f3sgq5f6soqo-Bqtoqs-Bquoqw-BytwqsOyuwqwOo5Byuwo0-Bytwqs0B60wq8hBz1wqwfo5Bquoo0-Bqtoqs0B60oq8iBr1oqwfy14q8Ry2gr8RotBmug40-Bmtg6s0Bn1g6wfv0g68zB30gq9zBusoqo-B60oqo-Bq1oqs-Bq2oqw-By1wqsPy2wqwP2swqk-BonB64ws8hBz5wswfytwss9Byuwsw9By1wus1By2wuw1Bs4m5B64os8iBr5oswfqtoss9Bquosw9By54s8Ry6gt8Rq1ous1Bq2ouw1Bshv4Dn5g8wfmt4sk9Bq54sk9By54so9Bmugtk9Bq6gtk9By6gto9BusotsP2sotsXm14uk1Bm2gvk1Bu0ovsO20ovsWv4wvkrB34wvorB64oso7Bskn5D3sotoP30ovoO34wvoNskn5Dvsotk7Bv0ovkzBv4wvkrBskn5Du0gi1fu4gi5f20g00f24g04f60ok0f64ok4fskntBusgi1e2sg00e6sok0eskn2B9Iusgi5rB2sg04rB6sok4rB9Qu0gi9rB20g08rB60ok8rBlcpcxclam5g8s8Bpaq5oss8Bxay5wss8BlWm1g6s8BpWq1oqs8BxWy1wqs8BlOnt6JgozxGntg6weqt4qk-Byt4qo-Bqugrk-Byugro-Bo5Byuwo0-Bytwqs0Bz1wqwfo5Bquoo0-Bqtoqs0Br1oqwfy14q8Ry2gr8RotBmug40-Bmtg6s0Bn1g6wfq14qk-By14qo-Bq2grk-By2gro-BonBz5wswfytwss9B24wss9B64w8s9Byuwsw9By1wus1By2wuw1Bs4m5Br5oswfqtoss9Bu4oss9B64ost9Bquosw9By54s8Ry6gt8Rq1ous1Bq2ouw1Bshn5Bn5g8wfmtg8s9Bu4g8s9B24gst9Bmug8w9Bq54sk9By54so9Bq6gtk9By6gto9Bm1g-s1Bm2g-w1Bshn5Dytoto7Byuoto8By1ovozBy2ovo0Bs4m5By8ot8Rqtotk7Bquotk8Bq1ovkzBq2ovk0Bshn5Bmtotk7Bq8otk7By8oto7Bmuotk8Bm1ovkzBm2ovk0Blam5g8s8Bu4g80f24gs1fpaq5oss8Bxay5wss8BpWr16Gqtom0-BquoqwegpxxHquoo0-Bqtoqs0Br1oqwfy14q8Ry2gr8RotB64ws8hBz5wswfytwss9Byuwsw9By1wus1By2wuw1Bo2B64os8iBr5oswfqtoss9Bquosw9By54s8Ry6gt8Rq1ous1Bq2ouw1Boen5g8wfv4g88rB34gs9rB64oso9Bq5oss9Bq6osw9By5wssPy6wswPskn5Dv0git9Bu4gi5f30g0s9B24g04f70oks9B64ok4fskntBvsgit1B3sg0s1B7soks1Bszs4Bvygit8Bm1g20Xm5g24Xq1om0Xq5om4Xm2g40Xm6g44Xq2oo0Xq6oo4XskntBvqgit0Bmtg20Wqtom0Wmug40Wquoo0Wskn2BvmgitsBs4m5B3yg0s8Bnzg2o8By1wm0Py5wm4PskntB3qg0s0Bnrg2o0Bytwm0Oskn2B3mg0ssBnng2osBshn5B7yoks8Brzomo8Bzzwmk8BskntB7qoks0Brromo0Bzrwmk0Bskn2B7mokssBrnomosBznwmksB5J5R1DyrwmwOyzwmwP1Fytwm0Oy1wm0P1J1RtDqromwWqzomwXtFqtom0Wq1om0XtJtR9C6qokwe6yokwf9E6sok0e60ok0f9I9QlcpcxchdlapaxahblWpWumooo9Bquoo5vBxW2mwok9Byuw44vBhXmn4ok9Biv444vBlOtK1KlLtM746kBr56Yv4os8agxhxH2sg6o0Bmtg6s0Bu0g6o-Bu4g8o9B746hBr56Jz56SgxxrDmtg24sBmzg4s-Bm5g8s8Br56Jz56Gu4oss8B64ost8B24wssPgzxnC2sg04sBmrg44a2yg4o-B24g8o8B746hBz56Su4oso8Bq5ost8BgyxnDusgi5sB2qg4o1Bmrg4s1Buyg4o-Bu4g8o8B746kBr56YgxxrDuqg40-B2qgo1-Bmrg41-Busg6w-B2sgqx-Bmtg6x-BskntBnn4o0Pjv4481Bm1g6s8Bmz4u0hBs0l5B3mwo0Pzuw481Bmng6wa20g6o8Biv4qwOi34qwP2ywu0hBs4m5Bvmoo0Xruoo91B2mg6o8Bu0g6o8Bmng6s8ByuwqwOy2wqwPiv4qwOi34qwPuyou0iBlOuqg4o1Busg6o0B1K746kBu4oso8Bq5ost8B24wsk8By5w8s8Bnzycn1yNnr6Ynt6Jg4izF2sg04sBmrg44a2yg4o-B24g8o8B74y0Br56Yv4os8agxhxHvqg44qB2qg4o-Bmrg4s-Bvsg64iB2sg6o-Bmtg6s-Bu4g8o8BskntBmuBpWumooo9Bquoo5vBu0g6w-Buyg-0mBxW2mwok9Byuw44vB20g68iB2yg-wVhXmn4ok9Biv444vBm1g68jBmzg-wdtK1KlLtM746kBr56Yv4os8agxhxHu4gi5vB2sg6o0Bmtg6s0B746hBr56Jz56SgxxrDmtg24sBm5g24nBr56Jz56Gu4oss8B64ost8B24wssPgzxnC2sg04sB24g04nBmrg44a746hBz56Su4oso8Bq5ost8BgyxnDusgi5sBu4gi5nB2qg4o1Bmrg4s1B746kBr56YgxxrDnn4o0Pjv4481Bmtg6s0Bn1g6wfmr4s0hBnzg-0jBm5g-s0Bs0l5B3mwo0Pzuw481Bmng6wa2sg6o0B30g6wXm1g68jBiv4qwOi34qwP2qws0hB3yg-0iBmzg-wd24g-o0Bs4m5Bvmoo0Xruoo91B2mg6o0Busg6o0Bmng6s0Bv0g68iB20g6o-Bm1g6s-ByuwqwOy2wqwPiv4qwOi34qwPuqos0iBvyg-wV2yg-o0Bu4g-o0Bmzg-s0Bsym5Div48w9Bq548w9By54sx9Bmrgt8Zi34-w1Bmzgv4Zm5wvwZmn4ok1Bskv4Byuw8w9B64w8w9By5w8x9B2qgt8Ri7gt8ay2w-w1B2ygv4R24wvwR2mwok1Bskv4Bquosx9B64osx9Bq5o8x9Buqgt8Ry6gt8Ri7gt8Zq2oux1Buygv4Ru4wvwRumooo1Bskv4Bskv4Bmtot8Zivots8Bm1ov4Zi3ovs0Bmn4ok1Bs0l5B2sot8Ri9ot8ayuoto8B20ov4Ry2ovo0B2mwok1Bs4m5Busot8Ry8ot8Ri9ot8Zquotk8Bu0ov4Rq2ovk0Bumooo1Blapau4os0nB64os1nBq5o81nBxahblWxW2mwok9Byuw44vBhXmn4ok9Biv444vBlOtK3s6hBnt6J2qg04sBmrg24sBgojrDuygix-B2qg4o1Bmrg4s1B30yxBn1yN2yg08sBmzg28sBgozrDuqg40-B2qgo1-Bmrg41-B2sg64iBmtg64jBskntBnn4o0Pjv4481Bm1g6s8Bmz4u0hBvyyNuqgix-B2yg4o7Bz5yH24wssPm54soPs0l5B3mwo0Pzuw481Bmng6wa20g6o8Biv4qwOi34qwP2ywu0hBvyyxBuqgix-Bmzg4sXz5yT24wssPm54soPlO3s6hB3qg00mBmrg44aggj1G3qg40Wmrg44rB3sg6wWmtg64jBskntBmuBuyg40-BxW2mwok9Byuw44vB20g68iB2yg-wVhXmn4ok9Biv444vBm1g68jBmzg-wdtK3s6hBnt6J2qg04sB24g04vBmrg24sBm5g24vBgojrD2qg4o1Bmrg4s1B1Mz56S24wssPm54soPlNw7g5tvBs0l5B24g04vBmtg64az56Gm54soPw7g5xvBnn4o0Pjv4481Bmtg6s0Bn1g6wfmr4s0hBnzg-0jBm5g-s0Bvq6J2qg4ozBz56G24wssPs0l5B3mwo0Pzuw481Bmng6wa2sg6o0B30g6wXm1g68jBiv4qwOi34qwP2qws0hB3yg-0iBmzg-wd24g-o0Bvq6hBmrg4sWz56Sm54soPsym2Dy5488iBiv48w9Bmrgt8Zi34-w1Bmzgv4Zm5wvwZmn4ok1Bs0l5By5w88jByuw8w9B2qgt8Ri7gt8ay2w-w1B2ygv4R24wvwR2mwok1BlWhXmn4ok9Biv444vBlOtK3s6hBnt6J20g00-Bmrg24sBgojrDuygix-Bmrg4sW30yxBn1yN3s6Sgwy6Huqg40Wmrg44rB2sg64iBmtg64jBskntBnn4o0Pjv4481Bm1g6s8Bmz4u0hBvyyN30yTuqgix-B2sg00-BlOnt6Jnr6Sm5g24nBggz1Gnrg40entg6wem5g8s8BskntBmuBuyg40X20g68iBhXmn4ok9Biv444vBm1g68jBmzg-wdtK3s6hBnt6Jmrg24sBm5g24vBgojrDmrg4sW3s6Smtg64alZwnk57rBwnk5_rBnn4o0Pjv4481Bmtg6s0Bn1g6wfmr4s0hBnzg-0jBm5g-s0Bvq6J3s6SsymnDv4os8sB74os9sBr5o89sB24wsk9By5w8s9By6w8w9Bm54sk6Bi74s8hBuqgt8Ruyg-o0BlWxW2mwok9Byuw44vBhXmn4ok9Biv444vBlO1Knt6Gmrg24sBm1g20-B2sg64a3yyHorC2sg04sB2yg0w-Bmrg44an1yHorC2qg44qBmrg44rB2sg64iBmtg64jBskntBnn4o0Pjv4481Bm1g6s8Bmz4u0hB30yT3yyHgwyzF3mwo0Pzuw481Bmng6wa20g6o8Biv4qwOi34qwP2ywu0hBnzyTn1yHg4yzFmuBxW2mwok9Byuw44vB20g68iB2yg-wVhXmn4ok9Biv444vBm1g68jBmzg-wd1Knt6Gmrg24sB2sg64aorC2sg04sBmrg44aorCnn4o0Pjv4481Bmtg6s0Bn1g6wfmr4s0hBnzg-0jB3s6S3q6GgwizF3mwo0Pzuw481Bmng6wa2sg6o0B30g6wXm1g68jBiv4qwOi34qwP2qws0hB3yg-0iBmzg-wdnr6Snt6Gg4izFskv4Bpcxchdlau4wvwN24wvwVm5wvwdpaxahblWu0g-4sB20gu5sBm1g-5sBpWumooo9Bquoo5vBxW2mwok9Byuw44vBhXmn4ok9Biv444vBlOusg680B2sgq90Bmtg690BtK746hBr56JgxxrDuygix-B2qg4o1Bmrg4s1B74yxBr5yNz56SgxxrDuqg40-B2qgo1-Bmrg41-Bvsg64nB3sgq5nBntg65nBskntBnn4o0Pjv4481Bmz4u0hBr5ycz5yT64os8agzxnC3mwo0Pzuw481Bmng6waiv4qwOi34qwP2ywu0hB74y0Bz5yHq5os8agyxnDvmoo0Xruoo91B2mg6o8Bmng6s8ByuwqwOy2wqwPiv4qwOi34qwPuyou0iB74yxBr5yNgxxrDmuBv0g680B30gq90Bn1g690Busoqo-B2swqk-Bmt4qk-BpWumooo9Bquoo5vBuyouosBxW2mwok9Byuw44vB2ywuksBhXmn4ok9Biv444vBmz4uksBtK746hBr56JgxxrD2qg4o1Bmrg4s1B746kBr56Yz56SgxxrDnn4o0Pjv4481Bmr4s0hBnz4uwNr56Yz56S64os8agzxnC3mwo0Pzuw481Bmng6waiv4qwOi34qwP2qws0hB3ywuwNmz4uksB746kBz56Gq5os8agyxnDvmoo0Xruoo91B2mg6o0Bmng6s0ByuwqwOy2wqwPiv4qwOi34qwPuqos0iBvyouwV2ywuksBmz4uksB746hBr56JgxxrDmr4s8hBq54s8hBy54s8iBiv4sw9Bmz4u4hBi34uw1Bmn4ok1Bs0l5B2qws8hB64ws8hBy5ws8jByuwsw9Bi7gt8a2ywu4hBy2wuw1B2mwok1Bs4m5Buqos8iB64os8iBq5os8jBquosw9By6gt8Ri7gt8Zuyou4iBq2ouw1Bumooo1BlWu0g-4sB20gu5sBm1g-5sBxW2mwok9Byuw44vBnzycmng2w9Bmrg2w-B2yg48aiv4o0Oi34o0PoyG3mwo0Pzuw481Bmng6waiv4qwOi34qwP2ywu0hBoyGmuBv0g680B30gq90Bn1g690Busoqo-B2swqk-Bmt4qk-BxW2mwok9Byuw44vB2ywuksBnr6Ymng2w1Bmzg28sB2qg44aiv4o0Oi34o0PozE3mwo0Pzuw481Bmng6waiv4qwOi34qwP2qws0hB3ywuwNmz4uksBozEv4wvksB34wvosBn5wvssBusoso9B64oso9Bq5oss9By5wssP2swsk9Bmt4sk9Bmuotk8Bu0ouo1B20wuk1Bm14uk1Bm2ovk0Bpauqoso8Buyouo0Bxa2qwsk8B2ywuk0Bhbmr4sk8Bmz4uk0BpWvm6S2mg4o1Bmng4s1Bruooo1Bghh1Hvmoo0Xruoo81B2mg6o0Bmng6s0ByuwqwOy2wqwPiv4qwOi34qwPoyGnr4swPiv48w9Bnz4uwOi34-w1Bnny0Bg4i2G3qwswPyuw8w9Bmrgtkai7gtsP3ywuwOy2w-w1Bmz4uk0B3mycgwi2GvqoswXquosx9B2qgt0Rmrgt0Zy6gto9Bi7gts9BvyouwWq2oux1B2ywuk0Bmz4uk0BvmyTgok2GntotsPivo9s8Bn1ovsOi3o_s0Bn5wvsNmn4ok1Bmr4sksBmz4uksBs0l5B3sotoPi9o98ayuo9o8B30ovoOy2o_o0B34wvoN2mwok1B2qwsksB2ywuksBs4m5Bvsotk8Bquo9o8By8o9o8Bi9o9s8Bv0ovkyBq2o_o0Bv4wvkqBumooo1BuqososBuyouosBla24g8o8Bm5g8s8Bpa64oso8Bq5oss8BxahblW20g6o8Bm1g6s8BxW2mwok9Byuw44vBo2B3mwo0Pzuw481Bmng6waiv4qwOi34qwP2ywu0hBomGmuB2sg6o0Bmtg6s0B30g6wXn1g6wfskn5Dmr4s8hBy54s8iBiv4sw9Bmz4u4hBi34uw1Bmn4ok1Bskn5D2qws8hBy5ws8jByuwsw9Bi7gt8a2ywu4hBy2wuw1B2mwok1Bskn5D74oswXr5oswfy5ws8Zy6ws8hBi74s8hBskn5D34g8wXn5g8wf2swsk9B64wsk9By5wss9Bq54sk6Bmt4sk9Bmugtk9Bq6gtk9B20wuk1Bm14uk1Bm2gvk1Bskn5Duygixfu0gi1fu4gi5f2yg0wf20g00f24g04f64ok4fskntBuqgixeusgi1e2qg0we2sg00es0l5Bumgixd2mg0wd7soks1B70oks9Bquoo0Wq2oo0Xyuwo0Oy2wo0Pskv4B7qoks0B7yoks8Bs0l5Bmzg2wXm1g20Xm5g24Xq5om4XskntBmrg2wWmtg20Ws4m5Bmng2wVrtomo1Br1omo9Biv4o0Oi34o0Pskv4Brromo0Brzomo8Bs4m5By5wm4PskntB1Ry5wm8xBtDqromwWqzomwXtFqtom0Wq1om0XtJmrg24iBmtg24qBm5g24XtR9C6qokwe6yokwf9E6sok0e60ok0f9I2qg04jB2sg04rB24g04f9QlcpcxchdlapaxahblWpWumooo9Bquoo5vBxW2mwok9Byuw44vBhXmn4ok9Biv444vBlOtK746hBr56Jv4os8agxhxHusgi5sBuyg4o-Bu4g8o8B746kBr56YgxxrDuqg40Wusg6wWtS1Sn1yHmzg28sBu0g6s8B20gqt8B74y0Br5ycouC20g08sBmzg48a74yxBouCu0gi9sBu4gi90B2yg4o9Bmzg4s9B74y0Br5yc30yTn1yHgozrDnn4o0Pjv4481Bmug6wem1g6s8Bmz4u0hB30yT3yyHgwyzF3mwo0Pzuw481Bmng6wamug6wW20g6o8Biv4qwOi34qwP2ywu0hBnzyTn1yHg4yzFvmoo0Xruoo91B2mg6o8Bu0g6o8Bmng6s8ByuwqwOy2wqwPiv4qwOi34qwPuyou0iBlOuqg4o1Busg6o0B746kBr56Yv4os8agxhxHvqg44qBvsg64iBu4g8o8Bsri5DmuBpWumooo9Bquoo5vBu0g6w-Buyg-0mBxW2mwok9Byuw44vB20g68iB2yg-wVhXmn4ok9Biv444vBm1g68jBmzg-wdtK746hBr56Jv4os8agxhxHusgi5sBu4gi5nB746kBr56YgxxrDnn4o0Pjv4481Bn1g6wfnzg-0jBs0l5Bi3xB3mwo0Pzuw481Bmn4ok9Biv444vB30g6wXm1g68jB3yg-0iBmzg-wdsui2Dvmoo0Xruoo91B2mg6o0Busg6o0Bmng6s0Bv0g68iB20g6o-Bm1g6s-ByuwqwOy2wqwPiv4qwOi34qwPuqos0iBvyg-wV2yg-o0Bu4g-o0Bmzg-s0B746kBr56YgxxrDmz4o4Pq54s8hBiv4sw9Bi34uw1Bmn4ok1Bskv4B2ywo4P64ws8hByuwsw9Bi7gt8ay2wuw1B2mwok1Bskv4Bquosx9B64osx9Bq5o8x9Buqgt8Ry6gt8Ri7gt8Zq2oux1Buygv4Ru4wvwRumooo1Bskv4Bmugsx9By6gto9Bi7gts9Bskv4Bm14q4Pq54s8pBivots8Bi3ovs0Bi7wvssBmn4ok1Bs0l5B20wq4P64ws8pBi9ot8ayuoto8By2ovo0By6wvosB2mwok1BlapahblWpWumooo9Bquoo5vBhXmn4ok9Biv444vBlOvs6kBuqgi5sBu0g6o-Bu4g8o9B3yy0Br56Juyg4o9Bmzgot9BlVw7g55kBw7g59kBuqg40Wusg6wWtS1Sv0y0Bn1yHu4gi91Bmzg28sBgoz9Cmzg48atUr5ycu4ossXlVw7g5xiBw7g55iBu4gi91Bm1g6sXr5yNw7g51iBu0gi9sBu4gi90B2yg4o9Bmzg4s9BoyGnn4o0Pjv4481Bmug6wem1g6s8Bmz4u0hB3yyHuyg4o7Br5yNu4ossXtKtMtUw7g5lkBw7g5pkBu0gi1-Bw7g5tkBusgi5sBtUw7g5xkBw7g51kBvmoo0Xruoo91Bmng6sUu0g6o8Biv4qwOi34qwPuyou0iB3yy0Bmzg48ar5ycu4ossXlOvs6kBvqgi1mBggj1Gvqg44qBvsg64iBszk5DmuB2ygo1-BpWumooo9Bquoo5vBu0g6wXuyg-0iBhXmn4ok9Biv444vBm1g68jBmzg-wdvs6kBuqgi5sBu4gi5vBr56Jw7g5hkBnn4o0Pjv4481Bn1g6wfnzg-0jBsym7Cvmoo0Xruoo91Bmng6sUusg6o0Bv0g68iBm1gq9jBiv4qwOi34qwPuqos0iBvyg-wVmzguxdu4g-o0BozEmz4o4Pq54s8hBiv4sw9Bi34uw1Bmn4ok1BlWpWumooo9Bquoo5vBlOvs6kBvq6JgokzFuqg40Wusg6wWtSn1yNu0g6sX3yy0BtYw7g5lGw7g5pGu0gi9sBu4gi90B2yg4o7BoyGvmoo0Xruoo91Bu0g6o8Buyou0iB3yy0Bn1yNlOvs6kBvq6Ju4gi5nBggj1Gvqg44qBvsg64iBu4g8o8Bszk5DmuB2ygo1fm1gq9jBvs6kBvq6Jvmgi5sBggj1Gq5os9jBquosx9Buqgt8Ri7gt8Zq2oux1Buygv4Ru4wvwRumooo1Bskv4Bmugsx9Bi7gtsXskv4Busot8Ry8ot8Ri9ot8Zquotk8Bu0ov4Rq2ovk0Bumooo1Blapau4os0nB64os1nBq5o81nBxahblWxW2mwok9Byuw44vBhXmn4ok9Biv444vBlOvq6hBuygix-B30yxBn1yN2yg08sBmzg28sBgozrDuqg40WtS30yxBn1yN2yg08sBmzg28sBgozrD2yg4o9Bmzg4s9B30yTn1yHgozrDnn4o0Pjv4481Bmug6wem1g6s8Bmz4u0hBvyyN30yT3yyHvq6Jgok6H3mwo0Pzuw481Bmng6wamug6wW20g6o8Biv4qwOi34qwP2ywu0hBvyyxBnzyTn1yHvq6hBgok6HmuBuyg40-BxW2mwok9Byuw44vB20g68iB2yg-wVvq6JhXmn4ok9Biv444vBm1g68jBmzg-wdw7g51jBnn4o0Pjv4481Bn1g6wfnzg-0jBs0l5Bi3xB3mwo0Pzuw481Bmn4ok9Biv444vB30g6wXm1g68jB3yg-0iBmzg-wdvq6hBsym2Dmz4o4Piv4sw9Bi34uw1Bmn4ok1Bs0l5B2ywo4Pyuwsw9Bi7gt8ay2wuw1B2mwok1BlWhXmn4ok9Biv444vBlOvq6hBuygix-B30yxBn1yNmzg28sBgozrDuqg40WtS30yxBn1yNmzg28sBgozrDmzg4sX30yTm1g68aw7g5tiBnn4o0Pjv4481Bmug6wem1g6s8Bmz4u0hBvyyN30yTvq6Jgok6HmuBuyg40X20g68iBvq6JhXmn4ok9Biv444vBm1g68jBmzg-wdw7g5xjBnn4o0Pjv4481Bn1g6wfnzg-0jBsymnDv4os8sB74os9sBr5o89sBy6ws8hBi74s8hBuqgt8Ruyg-o0BlWxW2mwok9Byuw44vBhXmn4ok9Biv444vBlO1Sn1yHmzg28sB20g68aouC20g08sBmzg48aouC1Sn1yHmzg28sB20g68aouC20g08sBmzg48aouCnn4o0Pjv4481Bmug6wem1g6s8Bmz4u0hB30yT3yyHgwyzF3mwo0Pzuw481Bmng6wamug6wW20g6o8Biv4qwOi34qwP2ywu0hBnzyTn1yHg4yzFmuBxW2mwok9Byuw44vB20g68iB2yg-wVhXmn4ok9Biv444vBm1g68jBmzg-wdw7o4tjBnn4o0Pjv4481Bn1g6wfnzg-0jBs0l5Bi3xB3mwo0Pzuw481Bmn4ok9Biv444vB30g6wXm1g68jB3yg-0iBmzg-wdsym2Dmugsx9By6gto9Bi7gts9Bskv4Bmuoto8By8oto8Bi9ots8Bm6wvosBpcusotoPu4wvoNpaxahblWu0g64nB20gq5nBm1g65nBpWumooo9Bquoo5vBnzyT3yyH2mg0w9Bmng2w9Bvyg48aggj1Hvmoo0Xruoo91B2mg6o0Bmng6s0ByuwqwOy2wqwPiv4qwOi34qwPuqos0iBuyou0iB74yxBr5yNgxxrDv0g680B30gq90Bn1g690BpWumooo9Bquoo5vBuyouosBxW2mwok9Byuw44vB2ywuksBr56Y64os8ahXnn6kBnzg20nBjv4ok1Bgjx0Hnn4o0Pjv4481Bnz4uwNs0l5Bi3xB3mwo0Pzuw481Bmn4ok9Biv444vB3ywuwNmz4uksB746kBq5os8asym2Dvmoo0Xruoo91B2mg6o0Bmng6s0ByuwqwOy2wqwPiv4qwOi34qwPuqos0iBvyouwV2ywuksBmz4uksB746kBr56YgxxrDmz4o4Pq54s8hBiv4sw9Bi34uw1Bmn4ok1B746kBs0l5B2ywo4P64ws8hByuwsw9Bi7gt8ay2wuw1B2mwok1Br56YlWu0g64nB20gq5nBm1g65nBpWumooo9Bquoo5vBnzyTmng2w9Buyg4sXiv4o0Oi34o0PomGvmoo0Xruoo91Bmng6sUiv4qwOi34qwPuqos0iBuyou0iBomGv0g680B30gq90Bn1g690BpWumooo9Bquoo5vBuyouosBhXmn4ok9Biv444vBmz4uksBvq6hBw7g5pjBnn4o0Pjv4481Bnz4uwNsymnDvmoo0Xruoo91Bmng6sUiv4qwOi34qwPuqos0iBvyouwVmz4uksBonEuqos8iB64os8iBq5os8jBquosw9By6gt8Ri7gt8Zuyou4iBq2ouw1Bumooo1BlWu0g64nB20gq5nBm1g65nBnzyT3yyH2mg0w9Bmng2w9BggzrDv0g680B30gq90Bn1g690BxW3m6Y3yg00nBmng40amzg48azuwok1Bgix0Hi3xB3mwo0Pzuw481Bmn4ok9Biv444vB3ywuwNmz4uksBozEvsotk6Bquo9o8Bv0ovkyBq2o_o0Bv4wvkqBumooo1Buqg8osBuyg-o0Bpa64oso8Bq5oss8BxahblW20g6o8Bm1g6s8BnzyT3yyH2mg0w9Bmng2w9BggzrD30g6wXn1g6wfs4m5Dmz4o4Piv4sw9Bi34uw1Bnn6hBm1g20nB2mg40am2g40fyuwo0Oy2wo0Pgjx0G2ywo4Pyuwsw9Bi7gt8ay2wuw1B3m6J20g00nBmng40am2g40Xgix0G74oswXr5oswfy6ws8hBi74s8hBskn5Duygixfu0gi1fu4gi5f2yg0wf20g00f64ok4fs0l5Buqgixeusgi1e3qg0s0B3sg0s1B34g0s-Bs0l5Bumgixd2mg0wd7soks1B70oks9Bquoo0Wq2oo0Xyuwo0Oy2wo0Pskv4B7qoks0B7yoks8Bs0l5Bmzg2wXm1g20Xq5om4X9C6qokwe6yokwf9E6sok0e60ok0f9I2qg04jB2sg04rB24g04f9Quygi9jBu0gi9rBu4gi9zBlcpcxchdlapaxahblWpWumooo9Bquoo5vB30yT3yyH3mg08sBmng40amug40Wggj1Hvmoo0Xruoo81B2mg6o8Bmng6s8ByuwqwOy2wqwPiv4qwOi34qwPlOvs6Yvq6Jggj1Gvqg44qBvsg64iBs4mtBmuBumg481Bmng491Bquoo0Wq2oo0Xiv4o0Oi34o0PxW2mwok9Byuw44vB20g68iB2yg-wVvs6Yvq6JgokzF3mwo0Pzuw481B30g6wX3yg-0iBsui2Div4sw9Bi34uw1Bmn4ok1Bskv4B2ywo4P64ws8hByuwsw9Bi7gt8ay2wuw1B2mwok1Bskv4Buqoo8yB64os8iBquosw9By6gt8Ri7gt8Zq2ouw1Bumooo1Bskv4Buqg48yB2yg48yBmug8w9Bq6gtk9By6gto9Bi7gts9Bm2g-w1Bskv4Bivots8Bi3ovs0Bi7wvssBmn4ok1BlapaxalWpWumooo9Bquoo5vB30yT2mg6o8ByuwqwOy2wqwP2yg-osB74y0BlOvs6Yuqgi5sBw7g5pBuqg40Wusg6wWs4mtBvmoo0Xruoo81B2mg6ojByuwqwOy2wqwPlOvs6Yvqgi1mBggj1Gvqg44qBvsg64iBs4mtBmuBumg48rBquoo0Wq2oo0XxW2mwok9Byuw44vB20g68iB2yg-wVvs6Yuqgi5sB746hBw7g5hS3mwo0Pzuw481B30g6wX3yg-0iBsyj-C2ywo4P64ws8hByuwsw9By2wuw1B2mwok1Bskv4Buqoo8yB64os8iBquosw9By6gt8Rq2ouw1Bumooo1Bskv4Buqg48yB2yg48yBmug8w9Bq6gtk7By6gto7Bm2g-w1B74y0Bskv4B20wq4P64ws8pBi9ot8ayuoto8By2ovo0By6wvosB2mwok1Bs4mtBusoq8yB64os8qBy8ot8Ri9ot8Zquotk8Bq2ovk0Bq6wvksBumooo1BlaxahblW30yT3yyH3mg08sBmng40amug40Wggj1HmuBmng40fiv4o0Oi34o0Pvq6hBxW2mwok9Byuw44vB20g68iB2yg-wVw7g5tR3mwo0Pzuw481B30g6wX3yg-0iBsyj2Div4sw9Bi34uw1Bmn4ok1BlW30yxB3yyH3mg08sBmug40Wggj1HmuBvq6hBxW2mwok9Byuw44vB20g68iB2yg-wVw7g5pR3mwo0Pzuw481B30g6wX3yg-0iBsym2D2ywo4Pyuwsw9Bi7gt8ay2wuw1B2mwok1BlW30yThXmn4ok9Biv444vBlOvq6hBw7g5pSuqg40Ws4usBnn4o0Pjv4o81Bmug6wevq6Jw7g5lSmuBmng40fiv4o0Oi34o0P20g68iBvq6hBw7g5lRuqg48yB2yg48yBmug8w9By6gtoPi7gtsPm2g-w1B30yToeusg68yB20g68yBmuotk8Bq8otk8By8oto8Bi9ots8Bm2ovk0Bm6wvksBpaxahbpWumooo9Bquoo5vBouCvmoo0Xruoo81B2mg6o0Bmng6s0ByuwqwOy2wqwPiv4qwOi34qwPuqos0iB74yxBojDiv4sw9Bi34uw1Bmn4ok1B74yxBpWumooo9Bquoo5vB3yyH2mg0w9Byuwo0Oy2wo0Pvq6Jw7g5lBvmoo0Xruoo81B2mg6ojByuwqwOy2wqwPuqos0iBonB2ywo4P64ws8hByuwsw9Bi7gt8ay2wuw1B3m6Yumg4o1Bmngot1Bquoo0Wq2oo0Xgix0Guqoo8yB64os8iBquosw9By6gt8Ri7gt8Zq2ouw1BvmyT2mg4o1Bmng4s1Bghh1Gvygit8Bv0git9Bv4git-B2yg0wf20g00f64ok4fs4mtBuqgixeusgi1e3qg0s0B3sg0s1B34g0s-Bs0l5Bumgixd2mg0wd7soks1B70oks9Bquoo0Wq2oo0Xyuwo0Oy2wo0Pskv4B7qoks0B7yoks8Bs0l5Bnrg2o0Bntg2o1Bn5g2o-BtRq5om8yB9C6qokwe6yokwf9E6sok0e60ok0f9Iuqgi5jBusgi5rBu4gi5f2qg04jB2sg04rB24g04f9Qlcm1g6s-Bi94q8xBpcxclamzg4s-Bi74o8xBpaxalWpWumooo9Bquoo5vB30yT3yyH3mg08sBmng40amug40Wuyg4o7Bggj1Hvmoo0Xruoo91B2mg6o8Bu0g6o8Bmng6s8Bmug64nByuwqwOy2wqwPiv4qwOi34qwPuyou0iBoyDmuBi3xBmng4s1Biv4o0O746kBpWumooo9Bquoo5vBu0g6wfuyg-0jBxW2mwok9Byuw44vB20g68iB2yg-wVw7o4tZ3mwo0Pzuw481B30g6wX3yg-0iBs4m5Bvmoo0Xruoo91B2mg6ojBv0g68iB20gqxfyuwqwOy2wqwPvyg-wV2ygu1jBsui5D2ywo4P64ws8hByuwsw9By2wuw1B2mwok1Bskv4Buyoo4X64os8iBquosw9By6gt8Rq2ouw1Bumooo1Bskv4Bnzg44fj74ok-Bmug8w9Biv48w9Bq6gtk9By6gto9Bi34u0hBmng2w9B746kBskv4B20wq4P64ws8pByuoto8By2ovo0By6wvosB2mwok1Bs4m5Bu0oq4X64os8qBy8ot8Rquotk8Bq2ovk0Bq6wvksBumooo1Blamzg4s-Bi74o8xBxalW30yT3yyH3mg08sBmng40amug40Wuyg4o7Bggj1HmuBi3xBmng4s1Buyg40fiv4o0OonE2ywo4Pyuwsw9By2wuw1B2mwok1BlWvyyN30yThXmn4ok9Biv4o0-Bmug64jBonEnn4o0Pjv4o81Bnug6s0BsjjnDmuBi3xBmng4s1Buyg40Xiv4o0O20g68iBonEnzg44fj74ok-Bmug8w9Biv48w9By6gtoPi34u0hBnn6hBg4i2Hn1g64fj94qk-Bmuotk8Bq8otk8By8oto8Bivo9s8Bi3o_s0Bm6wvksBi7w_ssBmng4s1Bmzg4s-Bpa746hBy6ws8hBlWu0g6s8B20gqt8BpWumooo9Bquoo5vBouCvmoo0Xruoo91B2mg6ojByuwqwOy2wqwPuyou0iBoyDv0g68jB30gq9jBs4mnDuyoo4X64os8iBquosw9By6gt8Rq2ouw1BozEuygixfu0gi1f2yg0wf20g00f64ok4flcm1g6s-Bi94q8xBpcxclamzg4s-Bi74o8xBpaxalWpWumooo9Bquoo5vBouCvmoo0Xruoo81B2mg6o8Bmng6s8Bmug64nByuwqwOy2wqwPiv4qwOi34qwPoyDmuBi3xBmng4s1Bumg48rB2mgo9rBquoo0Wq2oo0Xyuwo0Oy2wo0Piv4o0OozEyuwsw9By2wuw1B2mwok1Bn2ycmuBi3xBmng4s1Bumg48qBquoo0Wq2oo0Xiv4o0OonEquosw9By6gt8Rq2ouw1Bumooo1Bn2yTmuBi3xBmng4s1B2mg40Xyuwo0Oy2wo0Piv4o0OozEnzg44fj74ok-Bmug8w9Biv48w9Bq6gtk9By6gto9Bm2g-wdi34u0hBnn6kBg4i2Hyuoto8By2ovo0By6wvosB2mwok1Bs4m5By8ot8Rquotk8Bq2ovk0Bq6wvksBumooo1Blamzg4s-Bi74o8xBn2yTmuBi3xBmng4s1B2mg40Xyuwo0Oy2wo0Piv4o0OonEnzg44fj74ok-Bmug8w9Biv48w9By6gtoPm2g-wdi34u0hBoen1g64fj94qk-Bmuotk8Bq8otk8By8oto8Bivo9s8Bm2ovk0Bi3o_s0Bm6wvksBi7w_ssBmng4s1Bmzg4s-Bz66kBr66hBquosw9Byuwsw9Bg0xnCm2xBvqgit0Bvsgit1Bv4git-B3qg0s0B3sg0s1B34g0s-Bnug4o1Bn6g4o-Bn8g6o-B9Q64ok8zBpcu0oqo-Bxc20wqk-Bhdm14qk-Bpauyooo-Bxa2ywok-Bhbmz4ok-BpWumooo9Bquoo0-BouCvmoo0Xruoo81B2mg6o8Bmng6s8ByuwqwOy2wqwPiv4qwOi34qwPoyGnz4o8xBiv48w9Bi34u0hBnny0Bg4i2H3ywo8xByuw8w9Bi7g98amzg-way2wu0hB3mycgwi2Hvyoo8yBquosx9By6g9o9Bi7g9s9B2yg-osBmzg-ssBq2ou0iBvmyTgok2Hn14q8xBivo9s8Bmzg-ssBi34uwNi74uwOmng20nBsknnD30wq8xBi9o98ayuo9o8Bm1g-0a2yg-osBy2wuwNy6wuwO2mg00nBskn2Dv0oq8yBquo9o8By8o9o8Bi9o9s8Buyg-osB20g-osBm1g-ssBq2ouwVq6ouwWumgi1nBskn5Duygixfu0gi1f2yg0wf20g00f74oks-Bq6oo8yBy6wo8xBq8oq8yBy8wq8xBs0l5Bumgixd2mg0wd7soks1B70oks9Bquoo0Wq2oo0Xyuwo0Oy2wo0Pskv4B7qoks0B7yoks8Bs0l5Bv4git-Bmzg2wXm1g20Xr5omo-Bi74o8xBi94q8xBs4m5Bmng2wVrtomo1Br1omo9Biv4o0Oi34o0Pskv4Brromo0Brzomo8Bs4m5B34g0s-Bn5g2o-Bz5wmk-BtDqromwWqzomwXtFqtom0Wq1om0XtJmrg24iBmtg24qBtRmzg28iBm1g28qB9C6qokwe6yokwf9E6sok0e60ok0f9I2qg04jB2sg04rB9Q2yg08jB20g08rBlcu4g8o9Bm6gsx9Bpcxc64wsk9By6wsw9Bhdq54sk9Bi74sw9BpalWpWumooo9Bquoo5vBxW2mwok9Byuw44vBv0ycvyyNgo0zF3mwo0Pzuwo81Bmng6wamug6wWiv4qwOi34qwPv0y0BvyyxBvs6kBvq6hBgokzFvmoo0Xruoo91B2mg6o8Bu0g6o8Bmng6s8ByuwqwOy2wqwPiv4qwOi34qwPuyou0iBoyGmuB2mgo91Bmng491Byuwo0Oy2wo0Piv4o0Oi34o0Pvs6kBvq6hBvmgi5sBuygix-Bu0gi1-Bggj1Guqos8iBquosw9Buyou4iBq2ouw1Bumooo1Bskv4Br54s0Pj74s0nBq6gt8Zivgts9Bi3gvs1Bmn4ok1Bs0l5B74ws0Pz6ws0nBq6gt8Ri7gt8ayugto9Bi9ot8aq5ou4ay2gvo1B2mwok1BlWv0ycvyyNvmgi9sBuqgix-Busgi1-Bmng4sVmug44qBggj1HmuBmngo1fiv4o0Oi34o0Pvs6Yvq6Jvmgi5sBuygix-Bu0gi1-Bggj1Gq6Jusos8qB64os8qBq5os8rBquos0nBy6wswPy8ws0Pi74swPi94s0Pu0ou4qBq2ou0mBumooo1BlWxW2mwok9Byuw44vBvyyNuqgix-Bnu6Jmng40eiv4o0Oi34o0PskntB3mwo0Pzuwo81Bmng6wamug6wWiv4qwOi34qwPvyyxBvq6hBgok6HmuB2mg40Xuyg40Xmng40fyuwo0Oy2wo0Piv4o0Oi34o0Pvq6hBw7g5lNv4g88qBn6gs1nBmugto9By6gto9Bi7gts9By8oto8Bi9ots8B64wuk0Bq54uk0Bm2gvo1Bpcusoso9Bu0ouo1Bpauqoso8Buyouo0BpWumooo9Bquoo5vBxW3m6Ymng40azuwok1Bgix0H3mwo0Pzuwo81Bmng6waiv4qwOi34qwPoyGvmoo0Xruoo81B2mg6o0Bmng6s0ByuwqwOy2wqwPiv4qwOi34qwPoyGvqoswXquosx9BvyouwWq2oux1Bumgix1Bskv4Bq6Juqoso8Bvsos0Xquos1nBuyouo0Bv0ou0Wq2ou1mBumgi1mBskn5Duygixfu0gi1fu4gi5f3yg0s8B30g0s9B64ok4fm6g48yBy6wo4Pm8g68yBy8wq4PskntBuqgixeusgi1e3qg0s0B3sg0s1Bs0l5Bumgixd2mg0wd7soks1B70oks9Bquoo0Wq2oo0Xyuwo0Oy2wo0Pskv4B7qoks0B7yoks8Bs0l5Bnzg2o8Bn1g2o9Bq5om4Xi74o4Pi94q4PskntBnrg2o0Bntg2o1Bsh3Tmng2wVrtomo1Br1omo9Biv4o0Oi34o0Pskv4Brromo0Brzomo8Bs4m5Bztwmk1Bz1wmk9Bskv4Bzrwmk0Bzzwmk8B1Fytwm0Oy1wm0P1J1RtDmng2wVmrg2wWmzg2wXqromwWqzomwXiv4o0Oi34o0PtFqtom0Wq1om0XtJtR9C2mg0wd2qg0we2yg0wf6qokwe6yokwfyuwo0Oy2wo0P9E6sok0e60ok0f9I9Qlcpcxchdlapaxay5wss8Bi74swXlWpWumooo9Bquoo5vB30yTn1yHv0g68agojxHvmoo0Xruoo91Bu0g6o8Buyou0iBlOuqg4o1Busg6o0B1M746hBu4oso8Bq5ost8B24wsk7Bn1yNnt6Jn5g20-B20g68agoz5Hmtg64a20g6o-B24g8o9B74yxBr56Jv4os8agxhxHvqg44qBvsg64iB2sg6o-Bmtg6s-Bu4g8o8BskntBmuB20gqx-Bm1g6x-BpWumooo9Bquoo5vBu0g6wXuyg-0iB3s6Snt6G24g04vBm5g24vBvsg64agojxGvmoo0Xruoo91Busg6o0Bv0g68iBuqos0iBvyg-wVu4g-o0Bsuq4Dz5wswf24wss9B64w8s9Bj74so8Bm54so9Bq548o9BlWpWumooo9Bquoo5vBlOtK3s6hBnt6J20g00-Bm1g20-Bvsg64agojxGusgi5sBuyg4o-Bu4g8o8B30yxBn1yN2sg00-Bmtg20-Bv0g68agojxHuqg40Wusg6w-B2sgqx-Bmtg6x-BskntBvmoo0Xruoo91Bu0g6o8Buyou0iB30yxBn1yN2sg00-Bmtg20-BgozrDmuB20gqx-Bm1g6x-BpWumooo9Bquoo5vBu0g6wXuyg-0iBtK3s6hBnt6Jvsg64agojxGusgi5sBu4gi5nB1MlNwj7y6jBs0l5Bmtg64awj7y-jBvmoo0Xruoo91Busg6o0Bv0g68iBuqos0iBvyg-wVu4g-o0B3s6hBnt6JgojrDquosx9B64osx9Bq5o8x9Buqgt8Ry6gt8Ri7gt8Zq2oux1By5wus0Buygv4Ru4wvwRumooo1BlW30yTn1yHv0g68agojxHmuBu0g6w-B20gqx-Bm1g6x-B3s6Snt6G24g04vBm5g24vBvsg64agojxGmugsx9B24gsx9Bm5g8x9By6gto9Bi7gts9Bm2gux1By5wus0BpauqgtoPuygvoOu4wvoMpWumooo9Bquoo5vB30yTn1yH3s6Snt6Ggwy6Hvmoo0Xruoo81Busg6o0Bu0g6o8B1M746hBq5os8an1yNnt6Jg4y6H20g00-Bmtg64a74yxBr56JgxxrDquosx9B64osx9Bq5o8x9Bvqgtk6Bq2oux1BvygvkyBv4wvkiBumg4o1Busg8osBu0g-osB30yTn1yH3s6Snt6Ggwy6Hmtot8Zm1ov4Zs0l5Bi9hB2sot8R20ov4Rlapaxay5wss8B24ws0f64w80fi74swXlWpWumooo9Bquoo5vBn1yHu0g6sXmtg6s-Bm5g-s1Bnu6Guqg40Wusg6wWskntBvmoo0Xruoo91Bu0g6o8Buyou0iBlOuqg4o1Busg6o0BlNr56Ju4ossXm54sk6BlVw7gthvBskntBm1g6s-Bm5g8s9Br5yNu4ossXw7gtlvBvqg44qBvsg64iBmtgq5jBu4g8o8BskntBmuBm1gq9jBpWumooo9Bquoo5vBu0g6wXuyg-0iBnt6Gm5g24vBusg6sWtKtYpZw7g5tuBw7g51uBq5ossXw7g5xuBu4gi5nBpZw7g55uBw7g59uBvmoo0Xruoo91Busg6o0Bv0g68iBuqos0iBvyg-wVu4g-o0Bsuq4Dz5wswf34ws8rB74w88rBj74so8Bm54so9Bq548o9Bu4g-ozBlWpWumooo9Bquoo5vBlOtKnt6Jm1g20-Busg6sWvyyNu0gi9sBskntBusgi5sBuygix-Bn1yNmtg20-Bu0g6sXw7g5pvBuqg40Wusg6wWmtg64jBskntBvmoo0Xruoo91Bu0g6o8Buyou0iBn1yNmtg20-Bsh3zCmuBm1gq9jBsh3zCquosx9B64osx9Bq5o8x9B24ws0Py5ws8rBy6ws8sBi74swXuqgt8Rq2oux1Buygv4Ru4wvwRumooo1BlWn1yHu0g6sXmtg6s-Bm5g-s1Bnu6Gusg6wWskntBmuBu0g6wXm1g68jBnt6Gm5g24vBusg6sWwzk53rBmugsx9B24gsx9Bm5g8x9B64ws8pBy5ws8rBy6ws8sBi74swXm2gux1BpauqgtoPuygvoOu4wvoMpWumooo9Bquoo5vBn1yHnt6Gg4y6Hvmoo0Xruoo81Busg6o0Bu0g6o8BlNr56JlVwri2zlBskntBm1g20-Br5yNwri23lBq5os9jBquosx9Bvqgtk6Bq2oux1BvygvkyBv4wvkiBumg4o1Busg8osBu0g-osBn1yHnt6Gg4y6Husot8Ry8ot8Ri9ot8Zquotk8Bu0ov4Rq2ovk0Bumooo1Blapau4os0nB64os1nBq5o81nBxay5wss8Bi74swXlW30yTn1yHgozrDmuBuyg40X20g68iBm1g68jB3s6Snt6G24g04vBm5g24vBgojrD24wswPz5wswfm54soPj74so8BlWlOtK3s6hBnt6J20g00-Bm1g20-BgojrDuygix-B30yxBn1yN2sg00-Bmtg20-BgozrDuqg40W2sg64iBmtg64jBskntBmuBuyg40X20g68iBm1g68jBtK3s6hBnt6JgojrD1MlNwj7y6Rs0l5Bmtg64awj7y-Rv4os8sB74os9sBr5o89sB24wsk9By5w8s9By6w8w9Bm54sk6Bi74s8hBuqgt8Ruyg-o0BlW30yTn1yH2sg00-Bmtg20-BgozrDmuB20g68iBm1g68jB3s6Snt6GgojrDmugsx9B24gsx9Bm5g8x9By6gto9Bi7gts9Bm2gux1By5wus0B30yTn1yH3s6Snt6Ggwy6Hpcxchdlau4wvwN24wvwVm5wvwdpaxay5wss8Bi74swXlWu0g-4sB20gu5sBm1g-5sBpWumooo9Bquoo5vBouCvmoo0Xruoo91Buyou0iB74yxBr5yNgxxrDmuBv0g680B30gq90Bn1g690Busoqo-B2swqk-Bmt4qk-BpWvm6Suqgix1Bvygi1nBruooo1Bghh1Hvmoo0Xruoo91Buqos0iBvyouwV746hBr56JgxxrD64ws8hBz5wswfq54s8Rj74so8BlWu0g-4sB20gu5sBm1g-5sBvyyxBumgix9Buqgix-Bquoo0Wq2oo0XlO3s6hBnt6Jvsg64agojxGvsg64nB3sgq5nBntg65nBskntBmuBv0g680B30gq90Bn1g690Busoqo-B2swqk-Bmt4qk-Bvq6hBumgix1Buygi9sBquoo0Wq2oo0Xwr6yqZuqos8iB64os8iBq5os8jBquosw9By6gt8Ri7gt8Zuyou4iBq2ouw1By5wus0Bumooo1BlW30yTn1yH2sg00-Bmtg20-Bv0g68agojxHmuBv0g680B30gq90Bn1g690Busoqo-B2swqk-Bmt4qk-BorCmugto9By6gto9Bi7gts9BusotwP2sotwXmtotwfy5wus0Bm2gvo1Bu0ovwO20ovwWm1ovwev4wvksB34wvosBn5wvssB64oso9Bq5oss9BpavyyxBvq6hBumgix1Bquoo0Wq2oo0Xghh5HvqoswXquosx9BvyouwWq2oux1BvmyTgok2GntotsPn1ovsOn5wvsNs0l5Bi9hB3sotoP30ovoO34wvoNlau4g8o8Bm5gst8Bpaxa64wsk8By5wss8Bi74swXlWu0g6o8Bm1gqt8BpWumooo9Bquoo5vBoevmoo0Xruoo91Buyou0iBr5yNlOuqg4o1Busg6o0Bmtgqt0Bwth2nZvqg44qBvsg64iBntgqxeskntBmuBusg6o0Bmtgqt0Bv0g68iBn1gqxfpWvm6Guqgix1Bvygi1nBruooo1Bghh1Hvmoo0Xruoo91Buqos0iBvyouwVr56Js4m2D74wswPz5wswfq54s8Rj74so8Bsk30Duqos8iB64os8iBq5os8jBquosw9By5wssPy6wswPi74swXuyou4iBq2ouw1Bumooo1BlWn1yHmtg20-Busg6ozBmug64iBv0g68agojxHmuBusg6o0Bmtgqt0Bv0g68iBn1g6wfobv4g88iBn5gsxfusoso9B64oso9Bq5oss9By5wssPy6wswPi74swPmt4sk9Bmugto9Bu0ouo1Bm14uk1Bm2gvo1BpavyyNvq6Jumgix1Bquoo0Wq2oo0Xghh5HvqoswXquosx9BvyouwWq2oux1BvmyHgok2Gvsotk8Bquo9o8By8o9o8Bi9o9s8Bv0ovkyBq2o_o0Bv4wvkqBumooo1BuqososBuyouosBla24g8o8Bm5g8s8Bpa64oso8Bq5oss8Bxay5wss8Bi74swXlW30yxBn1yN2sg00-Bmtg20-Bmug6wWgojxHmuB2sg6o0Bmtg6s0B30g6wXn1g6wfonEz5wswfj74so8BlW30yxBn1yN2sg00-Bmtg20-Bmug6wWgojxHmuB2sg6o0Bmtg6s0B30g6wXn1g6wfonE74oswXr5oswfy5ws8Zy6ws8hBi74s8hBlW30yTn1yH2sg00-Bmtg20-Bmug6wWgojxHmuB2sg6o0Bmtg6s0B30g6wXn1g6wforC34g8wXn5g8wf2swsk9B64wsk9By5wss9By6wsw9Bq54sk6Bi74swPmt4sk9Bq6gtk6Bmugtk9B20wuk1Bm14uk1Bm2gvk1BomGuygixfu0gi1fu4gi5f20g00f24g04f64ok4fskntBuqgixeusgi1e2sg00es0l5Bumgixd7soks1B70oks9Bquoo0Wq2oo0Xs0l5By8hB3mg0ssB3qg0s0B3yg0s8B7qoks0B7yoks8Bzuwqs0Bz2wqs8Bz6wss8Bs0l5Bm1g20Xm5g24Xq5om4XskntBmtg20WtRm5g28yBq5om8yB9C2mg0wd2qg0we2yg0wf6qokwe6yokwfyuwo0Oy2wo0P9E6sok0e60ok0f9Iuqgi5jBusgi5rBu4gi5f9Qlcpcxchdlapaxay5wss8Bi74swXlWpWumooo9Bquoo5vB30yTn1yHnu6G2sg64iBv0g68agojxHvmoo0Xruoo91Bmug64iBu0g6o8Buyou0iBn1yN20g68a74yxB24wsk7B1Mwnh5liBwnh5piBmuB20gqx-Bm1g6x-BpWvm6Gvyg48qBruooo1Bghh1Hvmoo0Xruoo91Bv0g68iBvyg-wV1M746hB24wsk7Bwnh5tf24g04vB5Ywnh5xfwnh51fz5wswf24wss9B64w8s9Bj74so8BlWpWumooo9Bquoo5vBlO3s6hB20g00-BvyyxBu0gi9sBlVwnh5thBwnh5xhB2sg64iBtS30yxBn1yNv0g68agojxHu0gi9sB1UlVwnh51dwnh59dm1g68awnh55dvmoo0Xruoo91Bmug64iBu0g6o8Buyou0iB30yxBn1yN3s6hBgwy6HmuB20gqx-Bm1g6x-B3s6hBpWumooo9Bquoo5vBu0g6wXuyg-0iBwnh5pfvmoo0Xruoo91Bv0g68iBvyg-wVs-o4Duyoo4X64os8iBquosw9By6gt8Ri7gt8Zq2ouw1By5wus0Bumooo1Bnu6Gm2B2sg64iB30yTn1yH24g081Bv0g68agojxHuyg44X24g88iBmug8w9Bq6gtk9By6gto9Bi7gts9Bm2g-w1By5wus0Bn1yNu0g6s8B20gqt8B74yxBpWvm6Gruooo1Bghh1Hvmoo0Xruoo81B1Mwnh5xgBwnh51gBm14q4Py54s8qBi74s8sBy6gto7BlapalWpWumooo9Bquoo5vB30yTu0g6o7B2sg6o-B24g-o1Bnu6StS5Ywnh5xewnh51e5Ywnh55ewnh59evmoo0Xruoo91Bmug64iBu0g6o8Buyou0iB1M746hB24wsk7B1Uwnh55hBwnh59hB20g6o-B24g8o9B74yxBwnh5hiBmuB20gqxfpWumooo9Bquoo5vBu0g6wXuyg-0iB3s6S24g04vB5Ywnh59fwnh5hgBvmoo0Xruoo91Bv0g68iBvyg-wVsuqsDuyoo4X64os8iBquosw9Bq2ouw1Bumooo1BlW30yTu0g6o7B2sg6o-B24g-o1Bnu6Swnh5temuBu0g6wf20gqxf3s6S24g04vBwnh55fuyg44X24g88iBmug8w9Bq6gtk6Bm2g-w1BpWumooo9Bquoo5vB30yT3s6Sgwy6Hvmoo0Xruoo81Bu0g6o8B1M746hB1Uwnh5pgBwnh5tgB20g00-B74yxBwnh5hGi9hB2sot8R20ov4Rlapaxay5wss8B24ws0f64w80fi74swXlWpWumooo9Bquoo5vBn1yHnu6Gu0g6sXtSwnh5lewnh5pevmoo0Xruoo91Bmug64iBu0g6o8Buyou0iBn1yNwnh51hBmuBm1gq9jBpWvm6Gvyg48qBruooo1Bghh1Hvmoo0Xruoo91Bv0g68iBvyg-wVsuq4Dz5wswf34ws8rB74w88rBj74so8BlWpWumooo9Bquoo5vBlOtSn1yNu0g6sXwnh55gBu0gi9sBlVwnh59gBwnh5hhBtSn1yNu0g6sXwnh5pdu0gi9sBlVwnh5tdwnh5xdvmoo0Xruoo91Bmug64iBu0g6o8Buyou0iBn1yNsh3nCmuBm1gq9jBpWumooo9Bquoo5vBu0g6wXuyg-0iBwnh5lfvmoo0Xruoo91Bv0g68iBvyg-wVsh3zCuyoo4X64os8iBquosw9B24ws0Py5ws8rBy6ws8sBi74swXq2ouw1Bumooo1Bnu6Gm2Bn1yHu0g6sXwnh5heuyg44X24g88iBmug8w9B64ws8pBy5ws8rBy6ws8sBi74swXq6gtk6Bm2g-w1Bn1yNu0g6sXpWvm6Gruooo1Bghh1Hvmoo0Xruoo81Bwnh5lgBu0oq4X64os8qBy8ot8Ri9ot8Zquotk8Bq2ovk0Bq6wvksBumooo1Blaxay5wss8Bi74swXnu6Gm2B2sg64iB30yTn1yH24g081BgozrD24wswPz5wswfj74so8BlWlO3s6hB20g00-BvyyxBlVwnh5lhBwnh5phB2sg64iBtS30yxBn1yNgozrD1UlVwyzzyRwyzziBm1g68awyzz2RmuBuyg40X20g68iBm1g68jB3s6hBwjzziRuyg44X24g88iBmug8w9By6gtoPi7gtsPm2g-w1By5wus0B30yxBn1yN3s6hBobmuotk8Bq8otk8Bi9ots8Bm6wvksBxc2sotk6B24wvkqBpa746hBy5ws8Zy6ws8hBi74swXlWu0g64nB20gq5nBm1g65nBvyyNumgix9Bquoo0Wq2oo0XouCv0g680B30gq90Bn1g690BpWvm6Svygi1nBruooo1Bghh1Hvmoo0Xruoo91BvyouwVsyj5Duyoo4X64os8iBquosw9By6gt8Ri7gt8Zq2ouw1By5wus0Bvm6Su0gi1nBm2g48qBghh1G3sotoP30ovoO34wvoNpaxa64wsk8By5wss8Bi74swXlWu0g6o8Bm1gqt8BvyyNumgix9Bquoo0Wq2oo0Xoev0g68iBn1gqxfpWvm6Gvygi1nBruooo1Bghh1Hvmoo0Xruoo91BvyouwVs4m2D74wswPz5wswfj74so8Bsk30Duyoo4X64os8iBquosw9By5wssPy6wswPi74swXq2ouw1Bvm6Gu0gi1nBm2g48qBghh1Guygixfu0gi1f20g00f24g04f64ok4flcpcxchdlapaxay5wss8Bi74swXlWn1yNpWumooo9Bquoo5vBouCvmoo0Xruoo81Bmug64iB3s6hBwth59QmuBumg48qBquoo0Wq2oo0Xm1g68jB3s6hBobz5wswfj74so8BlWn1yNpWumooo9Bquoo5vBlO3s6hBwth51Q2sg64iBs0ltBvmoo0Xruoo81Bmug64iB3s6hBwth5xQmuBumg48qBquoo0Wq2oo0Xm1g68jB3s6hBwth5pQquosw9By6gt8Ri7gt8Zq2ouw1By5wus0Bumooo1Bn2yTnu6GEmug8w9Bq6gtk9By6gto9Bi7gts9Bm2g-w1By5wus0Bn1yN3s6hBpWvm6Gruooo1Bghh1Hvmoo0Xruoo81Bwth5Zm14q4Py54s8qBi74s8sBy6gto7Bs0ltBi9hB2swq8xBy5ws8rBy6ws8sBi74swXlapalWn1yNpWumooo9Bquoo5vBnu6Gwth5hQvmoo0Xruoo81Bmug64iBwth55QmuBumg48qBquoo0Wq2oo0Xm1g68jBobquosw9Bq2ouw1Bumooo1Bnu6Gm2Bn1yHwth59Pmug8w9Bq6gtk6Bm2g-w1Bn1yNpWvm6Gruooo1Bghh1Hvmoo0Xruoo81Bwth5tQy8ot8Ri9ot8Zquotk8Bq2ovk0Bq6wvksBumooo1Blaxay5wss8Bi74swXn2yTnu6GEz5wswfj74so8BlWn1yNlO3s6hBwth5d2sg64iBs0ltBmuBm1g68jB3s6hBwth5lQmug8w9By6gtoPi7gtsPm2g-w1By5wus0Bn1yNouC2sg64Xm1g68zBmuotk8Bq8otk8By8oto8Bi9ots8Bm2ovk0Bm6wvksBr6yNquosw9By6gt8Ri7gt8Zq2ouw1By5wus0BvmyTghh1Gvqgit0Bvsgit1Bv4git-B2sg00e9Q24g08zB64ok8zBlcu0g6o-Bq8oq8yBxchdlauyg4o-Bq6oo8yBxay5wss8Bi74swXlW30yxBn1yNgozrDmuBq2xBumg4o1Bquoo0W20g68iBm1g68jBorCz5wswfj74so8BlW30yxBn1yNgozrDmuBq2xBumg4o1Bquoo0W20g68iBm1g68jBwth5hZvyg48yBr6ooo-Bmugsx9Bquosx9By6gto9Bi7gts9Bm2g-0iBq2ou0iBy5wus0Bvm6Sgok2Hm14q4Py54s8qBi74s8sBy6gto7Bs0l5Bi9hB20wq4Py5ws8rBy6ws8sBi74swXlauyg4o-Bq6oo8yBlWn1yNpWumooo9Bquoo0-Bmug6wWobvmoo0Xruoo81Bnug6o0Bwth59YmuBq2xBumg4o1Bquoo0Wm1g68jBobvyg48yBr6ooo-Bmugsx9Bquosx9Bm2g-0iBq2ou0iBvm6Ggok2Hv0g68yBr8oqo-Bmuoto8By8oto8Bquo9o8Bi9ots8Bq2o_o0Bm6wvosBq6w_osBumg4o1Buyg4o-Bxaz56GgyxxHz5wswfj74so8BlW30yxBn1yNgojxH30g6wXn1g6wfs4m5Duygixfu0gi1f20g00f34g0s-B74oks-Bm6g48yBq6oo8yBm8g68yBq8oq8yBs0l5Bumgixd7soks1B70oks9Bquoo0Wq2oo0Xs0l5By8hB3mg0ssB3qg0s0B3yg0s8B7qoks0B7yoks8Bzuwqs0Bz2wqs8Bz6wss8Bs0l5Bv4git-Bm1g20Xn5g2o-Br5omo-B9C2mg0wd2qg0we2yg0wf6qokwe6yokwfyuwo0Oy2wo0P9E6sok0e60ok0f9Iuqgi5jBusgi5rB9Quygi9jBu0gi9rBlc24g8o9Bm6g8w9Bpc64oso9Bq6osw9Bxchdy54so9Bi74sw9By6gto7BlW30yxB2sg00-Bnu6hBumg44qBquoo0Wq2oo0XoemuBumg48qBquoo0Wq2oo0X20g68iB3s6hBobz54s0Xj74s0nBz6gtsXlW30yxB2sg00-Bnu6hBumg44qBquoo0Wq2oo0XskntBmuBumg48qBquoo0Wq2oo0X20g68iB3s6hBwn0z4My6Ri9hBy5wss8B2sws8pBi74swX20wu4pBlWpWumooo9Bquoo5vBoevmoo0Xruoo81Bmug64iBwn8ygNmuBumg48qBquoo0Wq2oo0Xob74os0Xr6os0nBy5ws8Zy6ws8hBy8ws8pBi74swXi94s0Xqugtk9Bq2gvk1Bumooo1Bn2yHnu6GE34g80Xn6g80nBmugtk9Bq6gtk9By6gto9Bi7gts9Bq8otk8Bi9ots8B64ouo0By5wusOm2gvk1Bxc30yxB3s6hBgqx4H3sws0P30wu0OpWvm6Gruooo1Bghh1Hvmoo0Xruoo81Bwn8y8Mvygit8Bv0git9B20g00f24g04f64ok4fm6g44Xq6oo4Xm8g64Xq8oq4XskntBvqgit0Bvsgit1B2sg00e9Quygi9jBu0gi9rB24g08zB64ok8zBm6g48yBq6oo8yBm8g68yBq8oq8yBxchdy54so9Bi74sw9By6gto7BlW30yxBpWumooo9Bquoo0-Bmug6wWoevmoo0Xruoo81Bnug6o0BsuyTmuBq2xBumg4o1Bquoo0W20g68iBorCz54s0Xj74s0nBz6gtsXlW30yxBpWumooo9Bquoo0-Bmug6wWwth51Mvmoo0Xruoo81Bnug6o0Bwn0zsMmuBq2xBumg4o1Bquoo0W20g68iBsuyTy6Ri9hB20wq4Py5wss8Bi74swXlWpWumooo9Bquoo0-Bmug6wWoevmoo0Xruoo81Bnug6o0Bwth5xMmuBq2xBumg4o1Bquoo0Wobvygit8Bv0git9B20g00f34g0s-B74oks-Bn6g4o-Br6ooo-Bn8g6o-Br8oqo-Bmugto9By6gto9Bqug9o9Bi7gts9By8oto8Bi9ots8By5wus0Bm2gvo1Bq2g_o1BvmyTggj1Gumgixd7soks1B70oks9Bquoo0Wq2oo0Xs0l5By8hB3mg0ssB3qg0s0B3yg0s8B7qoks0B7yoks8Bzuwqs0Bz2wqs8Bz6wss8Bs0l5Brtomo1Br1omo9BtJmtg24qBtRm1g28qB9C2mg0wd2qg0we2yg0wf6qokwe6yokwfyuwo0Oy2wo0P9Eumgi1jBusgi1eu0gi1f6sok0e60ok0fquoo0Wq2oo0X9I9Qlcpcq5oss9Bi94s0Pxclapaxay5wss8Bi74swXlWvyyN30yTuqg4o-B2sg6o-Bu4g-o0B24g-o1Bnu6JskntBmuBuyg40X20g68iBvq6J3s6Su4gi5nB24g04vB5YlZw7g51tBw7g55tBlZw7g59tBw7g5huBz5wswf24wss9B64w8s9Bm54soPj74so8Bs4u4Bi7pB64osxfy54so8Buqgt8Ry6gt8Ruygv4Ru4wvwRs4u4Bmugsx9B24gsx9Bm5g8x9By6gto9Bi7gts9Bm2gux1By5wus0B30yT3s6Sgwy6H2sot8R20ov4Rlapaxay5wss8B24ws0f64w80fi74swXlWvyyNuqg4o-Bu4g-o0Bnu6JskntBmuBuyg40Xvq6Ju4gi5nBlZw7g5ttBw7g5xtBz5wswf34ws8rB74w88rBm54soPj74so8Bu4g-ozBs4u4Bi7pB64osxf24ws0Py5ws8rBy6ws8sBuqgt8Ruygv4Ru4wvwRlWlOlZw7gtluBw7gtpuBskntBmuBlZwnk23qBwnk27qBmugsx9B24gsx9Bm5g8x9B64ws8pBy5ws8rBy6ws8sBi74swXm2gux1Bs4u4Br5os0fj94sk9By8ot8Rlapau4oss8B64ost8Bxay5wss8Bm54sk6Bi74s8hBlW30yT2sg6o-B24g-o1Bnu6Suqg40WskntBmuBuyg40X20g68iB3s6S24g04vBtKwnpjjjBwnpjnjB24wswPz5wswfn54s8Rj74sk8Bsk_hDi7pBv4os8jB74os9jB24wsk9By5w8s9By6w8w9Bm54sk6Buqgt8Ruyg-o0BlW30yT2sg00-Bnu6SskntBmuB20g68iB3s6Swnpjjfmugsx9B24gsx9Bm5g8x9By54s8Ri74s8hBy6gto7Bm2gux1B30yT3s6Sgwy6Hmuotk8Bq8otk8Bi9ots8Bq5ous1Bm2ovk0Bxc2sotk6B20ovkyBlau4g80nB24gs1nBm5g81nBpavyyNvq6Jgok6Hi7pBuqos8iB64os8iBy54so8By6gt8Ruyou4iBouCv4g88sB34gs9sBn5g89sB64oso7By5wssPy6wswPi74swPouC3sotoP30ovoO34wvoNlau4g8o8Bm5gst8BpavyyNvq6Jgok6Hi7pBuqos8iB64os8iBy5wssPy6wswPuyou4iBw7g2_iBv4g88iBn5gsxf64oso7By5wssPy6wswPi74swPpavyyNvq6Jghh5HvqoswXvyouwWskn2Duygixfu4gi5f20g00f24g04f64ok4fskntBuqgixe2sg00e9Qu4gi9zB24g08zB64ok8zBlcpcq5oss9Bi94s0Pxclapanu6Jm2BvyyNxay5wss8Bi74swX30yTlZwm20tawm209Fz5wswfm54soPj74so8Bs4u4Bi7pBuyoo4Xy54so8By6gt8Rnu6Sm2B30yTs4u4Buyg44Xm5g88jBmug8w9Bq6gtk9By6gto9Bi7gts9Bm2g-w1By5wus0B30yxBo2B20wq4Py5ws8rBy6ws8sBi74swXlapanu6Jm2BvyyNlZwm20lawm20pauyoo4XlWlOlZwm205awm209alZwm20hawm205FmuBlZwm20xawm201auyg44Xm5g88jBmug8w9Bq6gtk6Bm2g-w1Bo2Br5os0fq6os8sBj94sk9By8ot8Rlaxay5wss8Bm54sk6Bi74s8hBnu6Sm2B30yTtSwm205Zwm209Zz5wswfn54s8Rj74sk8Bsk_hDuyg44Xm5g88jBmug8w9By54s8Ri74s8hBy6gtoPm2g-w1B30yxBorC20g68yBm5g88rBmuotk8Bq8otk8By8oto8Bi9ots8Bq5ous1Bm2ovk0Bm6wvksBr66Ji7pBuyoo4Xy54so8By6gt8RouCuygixfv4git-B20g00f34g0s-B74oks-Blcm5g8s9Bm6g8w9Bpcq5oss9Bq6osw9Bi94s0Pn2yNnu6JEr5os0fr6os0nBy54s8Ri74s8hBj94sk9By6gt8Ry8ot8Rn2yTnu6SEn5g80fn6g80nBmugtk9Bq6gtk9By6gto9Bi7gts9Bq8otk8By8oto8Bi9ots8Bq5ous0By5wus0Bm2gvk1Bo2Bq6pBvmgitsBvsgit1Bv0git9B7soks1B70oks9Bruooo1Br2ooo9Br8oss9Bs4u4By8hB3mg0ssB3qg0s0B3yg0s8B7qoks0B7yoks8Bzuwqs0Bz2wqs8Bz6wss8Bs0l5Bv0git9Bn1g2o9Bm5g24Xq5om4Xi94q4XskntBvsgit1Bntg2o1Bs4u4B-ihBi9hB2mg0wd2qg0we2yg0wf6qokwe6yokwfnng2osBnrg2o0Bnzg2o8Brromo0Brzomo8Byuwo0Oy2wo0Pjv4qo0Bj34qo8Bj74so8BtFumgixdqtom0Wq1om0Xquoo0Wq2oo0XtJuqgixetRuygixf9E6sok0e60ok0f9I9Qlcpcxclam5g8s8Bpaq5oss8Bxay5wss8BlWn1yNmtg20-Bmug6wegozxHmuBmtg6s0Bn1g6wfu0g6s-B20gqt-BonBz5wswf24wss9B64w8s9Bs4m5By6pBr5oswfu4oss9B64ost9By5wss8BlWn1yHmtg20-Bmug6wegozxHmuBmtg6s0Bn1g6wfu0g6s-B20gqt-Bobn5g8wfmtg8s9Bu4g8s9B24gst9Bmug8w9Bq54sk9By54so9Bq6gtk9By6gto9Bm1g-s1Bm2g-w1Bo2B2sot8R20ov4Rs4m5Busot8Ry8ot8Ru0ov4Rlam5g8s8Bpaq5oss8Bu4os0f64os1fxay5wss8BlWn1yNmtg20-Bmug6we20g68agozxHmuBmtg6s0B20g68iBn1g6wfonB24wswPz5wswflWn1yNmtg20-Bmug6we20g68agozxHmuBmtg6s0B20g68iBn1g6wfonBy6pBr5oswfv4os8rB74os9rB24wsk8By5wss8BlWn1yHmtg20-Bmug6we20g68agozxHmuBmtg6s0B20g68iBn1g6wfobn5g8wfmtg8s9Bu4g8s9B24gst9Bmug8w9B64os8qBq5os8rBq6os8sBy54soPy6gtoPm1g-s1Bm2g-w1Bo2Bpcxclam5g8s8Bu4wvsN24wvsVpaq5oss8Bxay5wss8BlWn1yNmtg20-Bmug6wegozxHmuBmtg6s0Bn1g6wfv0g68zB30gq9zBusoqo-B2swqk-BonB64ws8hBz5wswfs4m5By6pB64os8iBr5oswfy5wss8BlWn1yHmtg20-Bmug6wegozxHmuBmtg6s0Bn1g6wfv0g68zB30gq9zBusoqo-B2swqk-Bobn5g8wfmt4sk9Bq54sk9By54so9Bmugtk9Bq6gtk9By6gto9BusotsP2sotsXm14uk1Bm2gvk1Bu0ovsO20ovsWv4wvkrB34wvorBo2B3sotoP30ovoO34wvoNs4m5Bvsotk7By8o9o7Bv0ovkyBv4wvkqBla24g8o8Bm5g8s8Bpa64oso8Bq5oss8Bxay5wss8BlWn1yNmtg20-B2sg6ozBmug6wW30g6sXgojxHmuB2sg6o0Bmtg6s0B30g6wXn1g6wfonBz5wswflWn1yNmtg20-B2sg6ozBmug6wW30g6sXgojxHmuB2sg6o0Bmtg6s0B30g6wXn1g6wfonBy6pB74oswXr5oswfy5ws8Zskv4D34g8wXn5g8wf2swsk9B64wsk9By5wss9By6wsw9Bq54sk6Bmt4sk9Bq6gtk6Bmugtk9B20wuk1Bm14uk1Bm2gvk1Bo2Bu0gi1fu4gi5f20g00f24g04f64ok4fskntBusgi1e2sg00e9Qu4gi9zB24g08zB64ok8zBlcpcxclam5g8s8Bpaq5oss8Bxay5wss8BlWn1yNmtg20-Bmug6wegozxHmuBmtg6s0Bn1g6wfu0g6s-B20gqt-BonBz5wswfs4m5By6pBr5oswfy5wss8BlWn1yHmtg20-Bmug6wegozxHmuBmtg6s0Bn1g6wfu0g6s-B20gqt-Bobn5g8wfmtg8s9Bmug8w9Bq54sk9By54so9Bq6gtk9By6gto9Bm1g-s1Bm2g-w1Bo2B20wq4Py5ws8rBy6ws8sBs4m5Bu0oq4Xq5os8rBq6os8sBy8ot8Rlam5g8s8Bxay5wss8BlWn1yNmtg20-Bmug6we20g68agozxHmuBmtg6s0B20g68iBn1g6wfonBz5wswflWn1yNmtg20-Bmug6we20g68agozxHmuBmtg6s0B20g68iBn1g6wfonBn5g8wfmtg8s9Bmug8w9By54soPy6gtoPm1g-s1Bm2g-w1Bo2Bmtotk7Bq8otk7By8oto7Bmuotk8Bm5wvkrBm6wvksBpar56JgxxxHy6pBr5oswfy5wss8Bobu0gi1fv4git-B20g00f34g0s-B74oks-Blcm5g8s9Bm6g8w9Bpcq5oss9Bq6osw9Bxcy5wss9By6wsw9BlWn1yNmtg20-Bmug6wegozxHmuBmtg6s0Bn1g6wfonBz5ws0fz6ws0nBs4m5Br5os0fr6os0nBy54s8Ry6gt8Ry8ot8RlWn1yHmtg20-Bmug6wegozxHmuBmtg6s0Bn1g6wfobn5g80fn6g80nBmt4sk9Bq54sk9By54so9Bmugtk9Bq6gtk9By6gto9Bq8otk7By8oto7Bm14uk1Bm2gvk1Bo2B7soks1B70oks9B9Iusgi5rB2sg04rB9Qu0gi9rB20g08rBlcpc64oso9By8ws0Plam5g8s8Bpaq5oss8Bxay5wss8BlWn1yNmtg20-Bmug6wegozxHmuBmtg6s0Bn1g6wfonB24wswPz5wswfs4m5By6pBu4oswXr5oswfy5wss8BlWn1yHmtg20-Bmug6wegozxHmuBmtg6s0Bn1g6wfobn5g8wfmtg8s9Bu4g8s9B24gst9Bmug8w9Bq54sk9By54so9Bq6gtk9By6gto9Bm1g-s1Bm2g-w1Bo2B74os0Xz8wsk9Blam5g8s8Bpau4oso8Bq5oss8Bxa24wsk8By5wss8BlWn1yNmtg20-Bmug6wegozxHmuBmtg6s0Bn1g6wfonB34ws8hBz5wswfsk3xDy6pBv4os8iBr5oswf24wsk8By5wss8BskvyDn5g8wfmtg8s9Bu4g8s9B24gst9Bmug8w9Bq5os8aq6os8iBy5ws8Zy6ws8hBm1g-s1Bm2g-w1Bo2Bmtotk7Bq8otk7By8oto7Bmuotk8B64ouo1Bm1ovkzBm2ovk0Blam5g8s8Bu4g80f24gs1fpar5yNgxxxHy6pBr5oswfy5wss8Boen5g8wfv4g88rB34gs9rBq5ossXq6oswXy5wssPy6wswPo2Bv0git9Bu4gi5f30g0s9B24g04f64ok4fq8oq4fy8wq4fskntBvsgit1B3sg0s1Bs8s4Bvygit8Bm1g20Xm5g24Xq5om4Xm2g40Xm6g44Xq6oo4XskntBvqgit0Bmtg20Wmug40Ws4m5Bq6pBvmgitsBrtomo1Br1omo9Bruooo1Br2ooo9Bq5ost8Bs4m5B3yg0s8Bnzg2o8By5wm4PskntB3qg0s0Bnrg2o0B1Ry5wm8xBtDmng2wVmzg2wXqromwWqzomwXiv4o0Oi34o0Pi74o8xBtFqtom0Wq1om0XtJmtg24qBm5g24XtR9C2mg0wd2yg0wf6qokwe6yokwfyuwo0Oy2wo0Py6wo8xB9E6sok0e60ok0f9I2sg04rB24g04f9Qlcpcxchdlauqg4o-Bmugo1-Bpa746hBr56Jv4os8agxhxHquJumooo1Bq2oo0Xuyoo4Xu4osw9B64osx9Bq5o8x9BlW30yTn1yHv0g68agojxHu0g6w-B20gqx-Bm1g6x-BtMw7g5pcw7g5tcvqg44Xnugo91Bm2gqx-Bpauyooo-Bu4oso8BpWumooo9Bquoo0-Busg6wW30yTn1yHv0g68agojxHvmoo0Xruoo81Bvsg64iBu0g6o8B1U74yxBq5os8an1yNs0l5Bm1g68ar5yN64os8awri2pbquJumooo1Bq2oo0Xvyoo8yBusg6wWv4os8iB64oso9Bq5oss9Bu0g-osB30yTn1yHgozrDm14q4Pq54s8pBs0l5Bi9hB20wq4P64ws8pBlauqg4o-Bmugo1-Bpar56Ju4ossXlWpWumooo9Bquoo5vBn1yHu0g6sXtMtSw7g55cw7g59ctSw7g5hdw7g5ldvmoo0Xruoo91Busg6o0Bu0g6o8Buyou0iBshn2Bm1gq9jBpWumooo9Bquoo5vBu0g6wXuyg-0iBshn2Bvmoo0Xruoo91Busg6o0Bv0g68iBvyg-wVshn2BquJumooo1Bq2oo0Xuyoo4Xu4oswXq5os8jBlWn1yHu0g6sXtMw7g5xcw7g51cu0g6wXm1g68jBtMw7g5hcw7g5lcvqg44Xnugo91Bm2gqx-Bpauyooo-Bu4oso8BpWumooo9Bquoo0-Busg6wWn1yHu0g6sXpZw7g5xbw7g51bvmoo0Xruoo81Bvsg64iBu0g6o8BlVr5yNshn2BpZw5xxzZw2x03ZquJumooo1Bq2oo0Xvyoo8yBusg6wWv4os8iBq5os9jBu0g-osBn1yHw7g5tbusot8Ry8ot8Ri9ot8Zquotk8Bu0ov4Rq2ovk0Bumooo1Bshn2Bmuoto8By8oto8Bi9ots8Bm6wvosBuqg4o1BpcusotoPu4wvoNpa746hBr56JgxxrDquJumooo1Bq2oo0Xuyoo4X64os8iBq5os8jBlW30yTn1yHv0g68agojxHv0g680B30gq90Bn1g690Bw7g59bvsotk6Bquo9o8Bv0ovkyBq2o_o0Bv4wvkqBumgi1mBuygi9sBpa746hBr56JgxhxH74oswXr5oswflW30yTn1yHgojxH30g6wXn1g6wfw7g55buygixfu0gi1fu4gi5f20g00f64ok4fs0l5Buqgixeusgi1e3sg0s1B34g0s-Bmug44qBm6g44Xs0l5Bumgixd7soks1B70oks9Bquoo0Wq2oo0Xs0l5By8hB3mg0ssB3yg0s8B7qoks0B7yoks8Bzuwqs0Bz2wqs8Bz6w8s8Bs0l5Bm1g20Xq5om4X9C2mg0wd2yg0wf6qokwe6yokwfyuwo0Oy2wo0Py6wo8xB9E6sok0e60ok0f9I2sg04rB24g04f9Quygi9jBu0gi9rBu4gi9zBlcpcxchdlauqg4o-Bmugo1-Br66JquJumooo1Bq2oo0X64os8iBn2yH20g68iBtMw7g5pPw7g5tPvqg44Xnug481Bq6oo8yBm2gqx-BpWumooo9Bquoo0-Busg6wW30yToevmoo0Xruoo81Bvsg64iB1U74yxBshn2B5Ywri2tOw7g5xOlauqg4o-Bmugo1-Bpa746hBlWpWumooo9Bquoo5vB30yTtMw7g55Pw7g5Vvmoo0Xruoo81Busg6o0Bshn2Bumg48qBquoo0Wq2oo0X20g68iBshn2BquJumooo1Bq2oo0X64os8iBlW30yTtMw7g5xPw7g51P20g68iBtMw7g5lPw7g5Rvqg44Xnug481Bq6oo8yBm2gqx-BpWumooo9Bquoo0-Busg6wW30yT5Yw7g51Ow7g55Ovmoo0Xruoo81Bvsg64iB1U74yxBshn2B5Ywri2pOw7g5Ni9hB20wq4P64ws8pBlauqg4o-Bmugo1-Br66JquJumooo1Bq2oo0Xn2yHtMw7g59Ow7g5hPvqg44Xnug481Bq6oo8yBm2gqx-BpWumooo9Bquoo0-Busg6wWoevmoo0Xruoo81Bvsg64iBw7g5lOusoq8yB64os8qBy8ot8Ri9ot8Zquotk8Bq2ovk0Bq6wvksBumooo1Bn2yHmuBuqg4o1Bm6g44X20g68iBonEusg68yB20g68yBmuotk8Bq8otk8By8oto8Bi9ots8Bm2ovk0Bm6wvksBuqg4o1Br66JquJumooo1Bq2oo0X64os8iBouCvygit8Bv0git9Bv4git-B20g00f64ok4flcusg6o-Bq8oq4Xxchdlauqg4o-Bmugo1-Bq6oo4XonEvqg44Xnugo91Br6ooo-Bumg64iBm2g6wXquoqwWq2oqwXouCs0l5Bi9hBlauqg4o-Bmugo1-Bq6oo4XonBvqg44Xnugo91Br6ooo-Bumg64iBm2g6wXquoqwWq2oqwXoevsg64Xr8oqo-Bmuoto8By8oto8Bquo9o8Bi9ots8Bm2ovo0Bq2o_o0Bm6wvosBq6w_osBvmyTvq6hBggj1Guqgixeusgi1e3sg0s1B34g0s-Bmug44qBm6g44Xs0l5Bumgixd7soks1B70oks9Bquoo0Wq2oo0Xs0l5By8hB3mg0ssB3yg0s8B7qoks0B7yoks8Bzuwqs0Bz2wqs8Bz6w8s8Bs0l5Bntg2o1Bn5g2o-Bshn2Brtomo1Br1omo9BtJmtg24qBm5g24XtRm1g28qB9C2mg0wd2yg0wf6qokwe6yokwfyuwo0Oy2wo0Py6wo8xB9Eumgi1jBusgi1eu0gi1f6sok0e60ok0fquoo0Wq2oo0X9I2sg04rB24g04f9Qlcpcq5oss9Bi94s0Pxclauqg4o-Bmugo1-Br66Juyoo4Xu4oswf64osxflW30yTwri21Y20g68iBwri2tYvqg44Xnugo91Bm2g6w-B30yTpavyyNv4gix-Bghh5Hvyoo8yBv4os8iB64osxfwri2lY20wq4P64ws8pBlauqg4o-Bmugo1-Br66Juyoo4Xu4oswXlWwri2xYwri2pYvqg44Xnugo91Bm2g6w-BpavyyNv4gix-Bghh5Hvyoo8yBv4os8iBwri2hYr5os0fj94sk9By8ot8Rlauqg4o-Bmugo1-Bpa746hBv4os8agxhxHuyoo4Xv4os8jB74os9jBlW30yTwri29X20g68iBwri25Xvqg44Xnugo91Bm2g6w-B30yTpauyooo-Bu4oso8B64ost8Bwri25Yvyoo8yBv4os8iB74os9jBwri21X20g68yBu4g80Xmuotk8Bq8otk8By8oto8Bi9ots8Bq5ous1Bm2ovk0Bm6wvksBouCuygixfu4gi5f20g00f64ok4flcpcq5oss9Bi94s0Pxcn2yTmuBuqg4o1Bm6g44Xr66hBwyj-wNlauqg4o-Bmugo1-Br66JlWwyj-0Nwyj-sNvqg44Xnug481Bq6oo8yBm2g6w-Bo2Br5os0fq6os8sBj94sk9By8ot8Rn2yTmuBuqg4o1Bm6g44XonEmuotk8Bq8otk8By8oto8Bi9ots8Bq5ous1Bm2ovk0Bm6wvksBr6yNouCuqgixe3sg0s1B34g0s-Bmug44qBm6g44X9Qu4gi9zB64ok8zBlc20g6o-By8wq8xBn2yTuyg40Xpcq5oss9Bi94s0Pr66Jwri2pXr5os0fq6os8sBj94sk9Bsxl2B30g64Xm2g680Bz8wqk-Bq8otk8Bi9ots8Bq5ous1Br66Juyoo4Xw-g5tXuygixfv4git-B20g00f74oks-Bm8g64Xy8wq8xBn2yTsxl2Bq6pBvmgitsBvsgit1Bv0git9B7soks1B70oks9Bruooo1Br2ooo9Br8oss9B9I2sg04rB24g04f9Q20g08rBlcu4g8o9Bxc64wsk9Bhdq54sk9Blauqg4o-Bmugo1-BonEvqg44Xnugo91Buyooo-Bm2gqx-BomGr54s0Ps0l5Bi9hB74ws0Pq54sk9Blauqg4o-Bmugo1-BonBvqg44Xnugo91Buyooo-Bm2gqx-Bo2Bv4g88qBuqoso8B64oso8Bq5oss8By8ws0Pi94s0PmugtkqBm6gtk6Buyg-o0Bm2gu1mBomGuygixfu4gi5f30g0s9B64ok4fm2g48qBm8gq5fy8wq4fs0l5Buqgixe3sg0s1B34g0s-Bmug44qBm6g44Xs0l5By8hB3mg0ssB3yg0s8B7qoks0B7yoks8Bzuwqs0Bz2wqs8Bz6w8s8Bs0l5Bv0git9Bn1g2o9Bq5om4Xi94q4X9C2mg0wd2yg0wf6qokwe6yokwfyuwo0Oy2wo0Py6wo8xB9Eumgi1jBusgi1e6sok0e60ok0fquoo0Wq2oo0Xq8oq4X9I2sg04rB24g04f9Quygi9jBu4gi9zBlc20g6o-Bm2g6w-Bz8yT64ws8pBlauqg4o-Bmugo1-Br66Jwjj2lMvqg44Xnug481Bq6oo8yBs4usB30g64Xn2g64nBy8wq4Pmugrk-Buqg8osBm6g8wXr66J64os8iBwzsjpMvygit8Bv4git-B20g00f64ok4fm2g40Xm8g64Xz8yTs4usBuqgixe3sg0s1B34g0s-Bmug44qBm6g44Xr66Juyoo4Xu4oswf64osxf-wg-walc20g6o-Bm2g6w-By8wq8xBouC30g64Xn2g64nBz8wqk-BwzsjtLq6pBvmgitsBvsgit1B7soks1B70oks9Bruooo1Br2ooo9Br8oss9Bs4usBy8hB3mg0ssB3yg0s8B7qoks0B7yoks8Bzuwqs0Bz2wqs8Bz6w8s8Bs0l5Bvsgit1Bntg2o1Bn5g2o-BtRm1g28qBq5om8yBi94q8yB9C2mg0wd2yg0wf6qokwe6yokwfyuwo0Oy2wo0Py6wo8xB9Eumgi1jBu0gi1f6sok0e60ok0fquoo0Wq2oo0Xq8oq8yB9Iuqgi5jBu4gi5f2sg04rB24g04fmug44qBm6g44Xm8g68yB9Qxcpa746hBlWvyyN30yTw7g5lXuyg40X20g68iBshn2Buyoo4X64os8iBs4u4B20wq4P64ws8pBpalWvyyNw7g5hXuyg40Xshn2Buyoo4XlWw7g59Ww7g55Wuygixf20g00f64ok4fxcn2yTr66hBs4u4Bpan2yNshn2BlWwm-kpNwm-kFm2xBvqgit0Bv4git-B3sg0s1B34g0s-Bnug4o1Bn6g4o-Bn8g6o-Bshn2Bq6pBvmgitsBv0git9B7soks1B70oks9Bruooo1Br2ooo9Br8ost9Bs4u4By8hB3mg0ssB3yg0s8B7qoks0B7yoks8Bzuwqs0Bz2wqs8Bz6w8s8Bs0l5By8Rv0git9Bv4git-Bn1g2o9Br5omo-Bn8gqt-Bj94qo-Br8ost9Bskn5D-ihBi9hB2mg0wd2yg0wf6qokwe6yokwfnng2osBnzg2o8Brromo0Brzomo8Byuwo0Oy2wo0Py6wo8xBjv4qo0Bj34qo8Bj748o8BtFumgixdqtom0Wq1om0Xquoo0Wq2oo0XtJuqgixemtg24qBm5g24Xmug44qBm6g44XtRuygixf9E6sok0e60ok0f9I2sg04rB24g04f9Qlcpcxcpar56JgxxxHr5oswfu4oss9B64ost9BlWn1yHgozxHn1g6wfu0g6s-B20gqt-BtMw7g5hbw7g5lb20wq4P64ws8pBpar56Ju4ossXgxxxHu4oswXr5oswflWn1yHu0g6sXgozxHu0g6wXn1g6wfs55hDusot8Ry8ot8Ru0ov4Rshn2By8oto7BpcusotoPu4wvoNpar56J64os8agxxxH64os8iBr5oswflWn1yHgozxHn1g6wfv0g68zB30gq9zBs55hDvsotk6Bv0ovkyBv4wvkqBpar56J74ossXgxhxH74oswXr5oswflWn1yH30g6sXgojxH30g6wXn1g6wfs55hDu0gi1fu4gi5f20g00f64ok4flcpcxcpar56JgxxxHr5oswflWn1yHgozxHn1g6wftMw-g59Nw-g5hOpar56JgxxxHr5oswflWn1yHgozxHn1g6wftMwj7h7Nwj7hLusoq8yBq5os8rBq6os8sBy8ot8RonBusg68yBm1g68zBm2g680Bq8otk7By8oto7Boeusgi1e3sg0s1B34g0s-Bshn2B7soks1B70oks9B9Iusgi5rB2sg04rB24g04f9Qu0gi9rB20g08rBlcpc64oso9By8ws0Ppar56Ju4ossXgxxxHu4oswXr5oswflWn1yHgozxHn1g6wfwui2xX74os0Xz8wsk9Bpar56Jv4os8agxhxHv4os8iBr5oswflWn1yHgozxHn1g6wfs55hDm1g68zBm2g680Bu4g80Xq8otk7By8oto7B64ouo1Boev0git9Bu4gi5f30g0s9B64ok4fq8oq4fy8wq4flcm1g6s-Bm2g6w-Boen1g64fn2g64nBpar56JgxxxHr5oswfwyujhMvsgit1B3sg0s1B34g0s-B9Qu0gi9rBu4gi9zB20g08rB64ok8zBm8g68zBq8oq8zBy8wq8zBpar56JgxxxHr5oswflWn1yHgozxHn1g6wfwmuy1Wv0git9Bv4git-B30g0s9B74oks-Bn8g6s-Br8oqs-Bz8wqs-Bskn5Dvygit8Bm1g20Xq5om4Xm2g40Xq6oo4Xoem2xBvqgit0Bntg2o1Bn5g2o-Bnug4o1Bn6g4o-Bm1g6s8Boeq6pBvmgitsBrtomo1Br1omo9Bruooo1Br2ooo9Bq5ost8Bs4m5Bq6J3yg0s8B34g0s-Bnzg2o8Bn5g2o-Bz5wmk-Bz6w8s8Bj748o8Bshn2B3mg0ssBnng2osBztwmk1Bz1wmk9Bzuw8ssBjv48osBz2w-ssBj34-osB1J1RtDmrg2wWmzg2wXqromwWqzomwXmugts9Bi7gts9Bqug9s9By54uo0Bm2gvs1Bq2g_s1Bumg4s1BtFmtg20Wm1g20Xqtom0Wq1om0Xi94s0XtJtR9C2qg0we2yg0wf6qokwe6yokwfy6wswfoe-kZy8hB3qg0s0B2sg00e3yg0s8B20g00f7qoks0B6sok0e7yoks8B60ok0fz6wss8BouCm5g24Xq5om4XskntBtRm5g28yBq5om8yB9C2qg0we2yg0wf6qokwe6yokwfy6wswfoe-kZy8hB3qg0s0B2sg00e3yg0s8B20g00f7qoks0B6sok0e7yoks8B60ok0fz6wss8BouCv4git-Bn5g2o-Br5omo-B9C2qg0we2yg0wf6qokwe6yokwfy6wswfoe-kZy8hB3qg0s0B2sg00e3yg0s8B20g00f7qoks0B6sok0e7yoks8B60ok0fz6wss8BouCy8R-kpB2sg00e20g00f6sok0e60ok0fntg2o1Bn1g2o9Brtomo1Br1omo9Bj94so9BouCulRy6R-ihBi9hBumgixd2qg0we2yg0wf6qokwe6yokwfnrg2o0Bmtg20Wnzg2o8Bm1g20Xrromo0Bqtom0Wrzomo8Bq1om0Xmug40Wm2g40Xquoo0Wq2oo0Xy5wss8Bj74so8Boeq2Jmu5B3yg0s8B30g0s9Bnzg2o8Bn1g2o9By5wm4PskntBquJ2xJm2xB3qg0s0B3sg0s1Bnrg2o0Bntg2o1By5wm8xBshn5Bm2B7yoks8B70oks9Brzomo8Br1omo9Bzzwmk8Bz1wmk9BskntBmuB6xB7qoks0B7soks1Brromo0Brtomo1Bzrwmk0Bztwmk1B1DyzwmwPzuwos1Bjv4oo1B1Fy1wm0P1Jy5wm4P1RtDqzomwXruoos1BtFq1om0XtJq5om4XtR9C6yokwf9E60ok0f9I64ok4f9Qlcpcusoqo-Bxc2swqk-Bhdmt4qk-Blapauqooo-Bxa2qwok-Bhbmr4ok-BlWpWvm6S2mg4o1Bmng4s1Buyg4o9Bghh1Hvmoo0X2mg6o0Bmng6s0Bu0g6o8By2wqwPi34qwPuyou0iBozEskn2Bnr4o4Pm5g8s8Bmz4u4hBi34uw1Bnn6kBg4i2G3qwo4Pmrg8wa24g8o8Bi74swP2ywu4hBy2wuw1B3m6Ygwi2Gvqoo4X2qg8osBmrg8ssBu4g8o8By6wswPi74swPuyou4iBq2ouw1Bvm6Sgok2Gskv4Bnt4q4Pmrg8ssBm5g8s9Bi74swPm14u4pBi34u0mBmng20mBs0l5B3swq4Pmtg80a2qg8osB24g8o9By6wswPi94s0P20wu4pBy2wu0mB2mg00mBs4m5Bvsoq4Xuqg8osB2sg8osBmtg8ssBu4g8o9Bq6oswXy8ws0Pi94s0Pu0ou4qBq2ou0mBumgi1mBszsuCpcusoqo-Bxc2swqk-Bhdmt4qk-BszsuCnt4q4Pmrg8ssBn5g80fi74swPmz4uk0Bn14u0Oi34-0mBmng20mBs0l5B3swq4Pmtg80a2qg8osB34g80Xy6wswPi94s0P2ywuk0B30wu0Oy2w-0mB2mg00mBs4m5Bvsoq4Xuqg8osB2sg8osBmtg8ssBv4g88qBq6oswXy8ws0Pi94s0Puyouo0Bv0ou0Wq2ou1mBumgi1mBszsuCuygixfu0gi1fu4gi5f2yg0wf20g00f24g04fs0l5Buqgixeusgi1e2qg0we2sg00e74oks-Bq6oo4Xy6wo4Pq8oq4Xy8wq4Pskn2Bumgixd2mg0wd70oks9Bq2oo0Xy2wo0Pskv4B7yoks8Bs0l5Bmzg2wXm1g20Xm5g24Xs4m5Bmrg2wWmtg20Wr5omo-Bi74o4Pi94q4Pskn2Bmng2wVr1omo9Bi34o0Pskv4Brzomo8Bs4m5BtDqzomwXruoos1BtFq1om0XtJq5om4XtRmzg28iBm1g28qBm5g28yB9C6yokwf9E60ok0f9I64ok4f9Q2yg08jB20g08rB24g08zBlcpcusoqo-Bxc2swqk-Bhdmt4qk-Blapauqooo-Bxa2qwok-Bhbmr4ok-BlWpWvm6S2mg4o1Bmng4s1Buyg4o9Bghh1Hvmoo0X2mg6o0Bmng6s0Bu0g6o8By2wqwPi34qwPuyou0iBozE2mgo91Bmng491By2wo0Pi34o0PozEnr4o4Pi34uw1Bnn6kBg4i2G3qwo4Pmrg8wai74swPy2wuw1B3m6Ygwi2Gvqoo4X2qg8osBmrg8ssBu4g8o8By6wswPi74swPuyou4iBq2ouw1Bvm6Sgok2G2qgo91Bm2go91Bmrg491By6wo4Pi74o4Pskv4Bnt4q4Pmrg8ssBi74swPi34u0mBmng20mBs0l5B3swq4Pmtg80a2qg8osBy6wswPi94s0Py2wu0mB2mg00mBszsuCvsoq4Xuqg8osB2sg8osBmtg8ssBu4g8o9Bq6oswXy8ws0Pi94s0Pu0ou4qBq2ou0mBumgi1mBszsuC2sgq90Bm2gq90Bmtg690By8wq4Pi94q4Pm6gs9sBpcusoqo-Bu4g80Xu0g-4qBpauqooo-Bxa2qwok-Bhbmr4ok-BpWvm6Suygix9B2mg4o1Bmng4s1Bghh1Hvmoo0X2mg6o0Bmng6s0By2wqwPi34qwPuyou0iBozEnr4o4Pi34uw1Bnn6kBg4i2G3qwo4Pmrg8wai74swPy2wuw1B3m6Ygwi2Gvqoo4X2qg8osBmrg8ssBy6wswPi74swPuyou4iBq2ouw1Bvm6Sgok2Gvsoq4Xuqg8osBv4g88qBq6oswXuyg-o0Bv0g-0Wq2ouwVumgi1mBszsuCuygixfu0gi1fu4gi5f3yg0s8B30g0s9B34g0s-Bs0l5Buqgixeusgi1e2qg0we2sg00e74oks-Bq6oo4Xy6wo4Pq8oq4Xy8wq4Pskn2Bumgixd2mg0wd70oks9Bq2oo0Xy2wo0Pskv4B7yoks8Bs0l5Bnzg2o8Bn1g2o9Bn5g2o-B9C6yokwf9E60ok0f9I64ok4f9Quygi9jBu0gi9rBu4gi9zB2yg08jB20g08rB24g08zBlcmtg6s-Bi94q4Ppcusoqo-Bxc2swqk-Blamrg4s-Bi74o4Ppauqooo-Bxa2qwok-BlWmng4s9Bi34o0PozEnng48rBumg481B2mgo91Bq2oo0Xy2wo0Pj34ok9BojD3qwo4Py2wuw1B3m6Ygwi2Gvqoo4X2qg8ojBy6wswPq2ouw1Bvm6Sgok2Gnrg48zBuqg481Bm2g481B2qgo91Bq6oo4Xy6wo4Pj74ok-Bmng6s8Bi34qwPozE3swq4P2qg8osBy6wswPy2wu0mB2mg00mBs4m5Bvsoq4X2sg8orBuqg8osBq6oswXy8ws0Pq2ou0mBumgi1mBszsuCntg68zBusg680Bm2g680B2sgq90Bq8oq4Xy8wq4Pj94qk-Bmrg8ssBm6g88jBi74swPi34-0mBmng20mBszsuCvygit8Bv0git9Bv4git-B3yg0s8B30g0s9B34g0s-Bn2g4o9Bn6g4o-Bn8g6o-Bpcusoqo-Bxc2swqk-Bhdmt4qk-Bpauqooo-Bxa2qwok-Bhbmr4ok-BpWvm6S2mg4o1Bmng4s1Bghh1Hvmoo0X2mg6o0Bmng6s0By2wqwPi34qwPozEnr4o4Pi34-w1Bnn6kBg4i2G3qwo4Pmrg8wai74swPy2w-w1B3m6Ygwi2Gvqoo4X2qg8osBmrg8ssBy6wswPi74swPq2oux1Bvm6Sgok2Gnt4q4Pmrg8ssBi74swPi34-0mBmng20mBs0l5B3swq4Pmtg80a2qg8osBy6wswPi94s0Py2w-0mB2mg00mBs4m5Bvsoq4Xuqg8osB2sg8osBmtg8ssBq6oswXy8ws0Pi94s0Pq2ou1mBumgi1mBszsuCuqgixeusgi1e2qg0we2sg00e74oks-Bq6oo4Xy6wo4Pq8oq4Xy8wq4Pskn2Bumgixd2mg0wd70oks9Bq2oo0Xy2wo0Pskv4B7yoks8Bs0l5Bmrg2wWmtg20Wr5omo-Bi74o4Pi94q4Pskn2Bmng2wVr1omo9Bi34o0Pskv4Brzomo8Bs4m5Bz5wmk-Bskn2Bz1wmk9Bskv4Bzzwmk8B1Fy1wm0Pzuwqs0Bjv4qo0B1Jy5wm4P1RtDmng2wVmrg2wWmzg2wXqzomwXruoos1Bi34o0Pi74o4PtFq1om0XtJq5om4XtR9C2mg0wd2qg0we2yg0wf6yokwfy2wo0Py6wo4P9E60ok0f9I64ok4f9Qlcpcusoqo-Bxc2swqk-Bhdmt4qk-Blapavq6hBumgix1Buyg4o-Bq2oo0Xghh5Hq2Jumooo9Bvqoo4Xu4g8o8Buyou4iBorCm2go91B24gsx9Bm5g8x9Bpavq6hBumgix1Bvyg48yBq2oo0Xghh5Hq2Jumooo9Bvqoo4Xv4g88iBvyg-wWu0g-o1BorCnt4q4Pm5g8s9Bm14u4pBs0l5Bi9hB3swq4Pmt4qk-B24g8o9B20wu4pBlapavq6Jumgix1Buyg4o-Bq2oo0Xghh5Hq2Jumooo9Bvqoo4Xu4g8o8Buyou4iBobm2go91Bm5gs9jBpavq6Jumgix1Bvyg48yBq2oo0Xghh5Hq2Jumooo9Bvqoo4Xv4g88iBvyg-wWu0g-o1Bobvsoq4Xuqg8osB2sg8osBmtg8ssBu4g8o9Bq6oswXy8ws0Pi94s0Pu0ou4qBq2ou0mBonEpcusoqo-Bxc2swqk-Bhdmt4qk-Blau4g80nB24gs1nBm5g81nBpavq6hBumgix1Buygix-Bq2oo0Xghh5Hq2Jumooo9Bvqoo4Xuyou4iBorCm2go91Bu0g64nB20gq5nBm1g65nBv4g88sB34gs9sBn5g89sBpavq6hBumgix1Bvygi5nBq2oo0Xghh5Hq2Jumooo9Bvqoo4XvyouwWorCnt4q4Pn5g80fn14u0Os0l5Bi9hB3swq4Pmt4qk-B34g80X30wu0Osz0tCvsoq4Xuqg8osB2sg8osBmtg8ssBv4g88qBq6oswXy8ws0Pi94s0Puyouo0Bv0ou0Wq2ou1mBonEuygixfu0gi1fu4gi5f20g00f24g04fs0l5Buqgixeusgi1e2sg00e74oks-Bq6oo4Xq8oq4Xy8wq4Pskn2Bumgixd70oks9Bq2oo0Xs0l5By8hB3mg0ssB3qg0s0B3yg0s8B7yoks8B2sgqt0Bz2wqs8Bz6wss8Bs0l5Bm1g20Xm5g24X9C2mg0wd2qg0we2yg0wf6yokwfy2wo0Py6wo4P9E60ok0f9I64ok4f9Quygi9jBu0gi9rBu4gi9zBlcpcusoqo-Bxc2swqk-Bhdmt4qk-Blapavq6hBumgix1Bq2oo0Xghh5Hq2Jumooo9Bvqoo4XorCuqg48yBm2g481Bq6oo4X24g88iBonEnt4q4Plapavq6hBumgix1Bq2oo0Xghh5Hq2Jumooo9Bvqoo4XorCuqg48yBm2g481Bq6oo4X24g88iBonEi9hB3swq4Pmt4qk-B24g8o9B20wu4pBlapavq6Jumgix1Bq2oo0Xghh5Hq2Jumooo9Bvqoo4Xobuqg48yBm2g481Bq6oo4XonBvsoq4Xuqg8osB2sg8osBmtg8ssBq6oswXy8ws0Pi94s0Pq2ou0mBonEusg680Bm2g680Bmtg690Bq8oq4Xi94q4Pm6g88sBxc2swqk-B24g88qB20g-0Wpavq6hBumgix1Bq2oo0Xghh5Hq2Jumooo9Bvqoo4XorC3swq4P34g80X30g-4qBsz0tCvygit8Bv0git9Bv4git-B20g00f24g04flcusg6o-Bq8oq4Xxc2swqk-Bhdmt4qk-Blauqg4o-Bq6oo4XonEvqg44Xm2go91Br6ooo-Bumg6o8Bq2oqwXorCnt4q4Ps0l5Bi9hB3swq4Pmt4qk-Blauqg4o-Bq6oo4XonBvqg44Xm2go91Br6ooo-Bumg6o8Bq2oqwXobvsg64X2sgq90Bm2gq90Bmtg690Br8oqo-By8wq4Pi94q4Puqg8osBm6g8wXq6oswXq2ou1mBonEuqgixeusgi1e2sg00e74oks-Bq6oo4Xq8oq4Xy8wq4Pskn2Bumgixd70oks9Bq2oo0Xs0l5By8hB3mg0ssB3qg0s0B3yg0s8B7yoks8B2sgqt0Bz2wqs8Bz6wss8Bs0l5Bmtg20Wr5omo-Bi94q4Pskn2Br1omo9BtJmtg24qBq5om4Xi94q4XtRm1g28qB9C2mg0wd2qg0we2yg0wf6yokwfy2wo0Py6wo4P9Eumgi1jBusgi1eu0gi1f60ok0fq2oo0Xq8oq4X9I64ok4f9Qlcxc3s6S20g6o-Bgqx4H3swq4P24g8o9B20wu4pBlapavq6Juyg4o-Bghh5Hvqoo4Xu4g8o8Buyou4iBlWlZw7g5tWw7g5xWsz0tCm2go91Bm5gs9jBs4u4Bm2g680Bxc3s6S30g64Xgqx4H3swq4P34g80X30wu0Osz0tCuygixfu4gi5f20g00f24g04flcxc3s6Sgqx4H3swq4Plapavq6Jghh5Hvqoo4XlWlZw2h55Lw2h59LlZw2h51Lw2h5Buqg48yBm2g481Bq6oo4Xm5g88jBonB2sg64Xm2g680By8wq4Pm5g88rBm6g88sBorCuqgixe2sg00e74oks-Bq6oo4Xy8wq4PonBq6pBvmgitsBvsgit1Bv0git9B70oks9Buqg4o1Br2ooo9Br8oss9BonBy8hB3mg0ssB3qg0s0B3yg0s8B7yoks8B2sgqt0Bz2wqs8Bz6wss8Bs0l5Bv0git9Bn1g2o9Bm5g24Xs4u4By8Rvsgit1Bntg2o1Br5omo-B2sgqt0Bj94qo-Br8otoPs4u4B-ihBi9hB2mg0wd2qg0we2yg0wf6yokwfnng2osBnrg2o0Bnzg2o8Brzomo8Bruooo1By2wo0Py6wo4Pmtgqt0Bj34qo8Bj74so8BtFumgixdq1om0Xq2oo0XobupRq6pBvmgitsBuqgixer1omo9Bq5om4Xr2ooo9BonB3yg0s8Bnzg2o8BtDmng2wVmrg2wWqzomwXruoos1Bi34o0Pi74o4PtFq1om0XtJq5om4XtRm1g28qBm5g28yB9C2mg0wd2qg0we6yokwfy2wo0Py6wo4P9E60ok0f9I64ok4f9Q20g08rB24g08zBlcpcusoqo-Bxc2swqk-Bhdmt4qk-Blauyg4o-Bm2go1-Bpavq6hBumgix1Bu4gi5nBq2oo0Xghh5Hq2Jumooo9Bvqoo4Xu4g8o8BorCvyg48yBn2go5vBpavq6hBumgix1Bu0gi9sBv4gix-Bq2oo0Xghh5Hq2Jumooo9Bvqoo4Xu0g6wXv4g88iBorCnt4q4Ps0l5Bi9hB3swq4Pmt4qk-Blauyg4o-Bm2go1-Bpavq6Jumgix1Bu4gi5nBq2oo0Xghh5Hq2Jumooo9Bvqoo4Xu4g8o8Bobvyg48yBn2go5vBpavq6Jumgix1Bu0gi9sBv4gix-Bq2oo0Xghh5Hq2Jumooo9Bvqoo4Xu0g6wXv4g88iBobvsoq4Xuqg8osB2sg8osBmtg8ssBu4g8o9Bq6oswXy8ws0Pi94s0Pu0ou4qBq2ou0mBonE2sgq90Bm2gq90Bmtg690By8wq4Pi94q4Pm6gs9sBuyg-osBpcusoqo-Bu4g80Xu0g-4qBpavq6hBumgix1Bq2oo0Xghh5Hq2Jumooo9Bvqoo4XorCvsoq4Xuqg8osBv4g88qBq6oswXv0g-0Wq2ouwVonEuygixfu0gi1fu4gi5f30g0s9B34g0s-Bm2g48qBm6g48yBs0l5Buqgixeusgi1e2sg00e74oks-Bq6oo4Xq8oq4Xy8wq4Pskn2Bumgixd70oks9Bq2oo0Xs0l5By8hB3mg0ssB3qg0s0B7yoks8B2sgqt0Bz2wqs8Bz6wss8Bs0l5Bn1g2o9Bn5g2o-B9C2mg0wd2qg0we6yokwfy2wo0Py6wo4P9E60ok0f9I64ok4f9Quygi9jBu0gi9rBu4gi9zB20g08rB24g08zBm2g48qBm6g48yBlcmtg6s-Bi94q4Ppcusoqo-Bxc2swqk-Bpavq6hBumgix1Bq2oo0Xghh5Hq2Jumooo9Bvqoo4XorC3swq4Ppavq6Jumgix1Bq2oo0Xghh5Hq2Jumooo9Bvqoo4Xobvsoq4X2sg8orBuqg8osBq6oswXy8ws0Pq2ou0mBonEntg68zBusg680B2sgq90Bq8oq4Xy8wq4Pj94qk-Bpavq6hBumgix1Bq2oo0Xghh5Hq2Jumooo9Bvqoo4XorCvygit8Bv0git9Bv4git-B30g0s9B34g0s-Bn2g4o9Bn6g4o-Bn8g6o-Bpcusoqo-Bxc2swqk-Bhdmt4qk-Bpavq6hBumgix1Bq2oo0Xghh5Hq2Jumooo9Bvqoo4XorCnt4q4Ps0l5Bi9hB3swq4Pmt4qk-Bpavq6Jumgix1Bq2oo0Xghh5Hq2Jumooo9Bvqoo4Xobvsoq4Xuqg8osB2sg8osBmtg8ssBq6oswXy8ws0Pi94s0Pq2ou1mBonEuqgixeusgi1e2sg00e74oks-Bq6oo4Xq8oq4Xy8wq4Pskn2Bumgixd70oks9Bq2oo0Xs0l5By8hB3mg0ssB3qg0s0B7yoks8B2sgqt0Bz2wqs8Bz6wss8Bs0l5Bmtg20Wr5omo-Bi94q4Pskn2Br1omo9BtJmtg24qBq5om4Xi94q4XtRm1g28qBm5g28yB9C2mg0wd2qg0we6yokwfy2wo0Py6wo4P9Eumgi1jBusgi1eu0gi1f60ok0fq2oo0Xq8oq4X9I64ok4f9Q20g08rB24g08zBlcxc3s6Sgqx4H3swq4Plauyg4o-Bm2go1-Bpavq6Ju4gi5nBghh5Hvqoo4Xu4g8o8Bw7g5xLvyg48yBn2go5vBpavq6Jv4gix-Bghh5Hvqoo4Xv4g88iBsnsuC2sg64Xm2g680By8wq4Pu4g80Xm6g88sBuyg-osBorCuygixfu4gi5f30g0s9B34g0s-Bm2g48qBm6g48yBlc2sg6o-By8wq4PorC3sg68yBz8wqk-Bpavq6Jghh5Hvqoo4Xw-g5pLuqgixe2sg00e74oks-Bq6oo4Xy8wq4PonBq6pBvmgitsBvsgit1Bv0git9B70oks9Buqg4o1Br2ooo9Br8oss9BonBy8hB3mg0ssB3qg0s0B7yoks8B2sgqt0Bz2wqs8Bz6wss8Bs0l5Bv0git9Bn1g2o9Bn5g2o-B9C2mg0wd2qg0we6yokwfy2wo0Py6wo4P9Eumgi1jBusgi1e60ok0fq2oo0Xq8oq4X9I64ok4f9Quygi9jBu4gi9zB20g08rB24g08zBm2g48qBm6g48yBm8g64Xxc3s6Sgqx4H3swq4Ppavq6Jghh5Hvqoo4Xw7g5lLvygit8Bv4git-B30g0s9B34g0s-Bn2g4o9Bn6g4o-Bn8g6o-Bxc3s6Sgqx4H3swq4Ppavq6Jghh5Hvqoo4Xw7g5hLuqgixe2sg00e74oks-Bq6oo4Xy8wq4PonBq6pBvmgitsBvsgit1B70oks9Buqg4o1Br2ooo9Br8oss9BonBy8hB3mg0ssB3qg0s0B7yoks8B2sgqt0Bz2wqs8Bz6wss8Bs0l5By8Rvsgit1Bntg2o1Br5omo-B2sgqt0Bj94qo-Br8otoPs4u4B-ihBi9hB2mg0wd2qg0we6yokwfnng2osBnrg2o0Brzomo8Bruooo1By2wo0Py6wo4Pmtgqt0Bj34qo8Bj74so8BtFumgixdq1om0Xq2oo0XobupRq6pBvmgitsBuqgixer1omo9Bq5om4Xr2ooo9BonB3qg0s0Bnrg2o0Bz5wmk-Bz6gt0Xj7gt0fq6pBskn2B3mg0ssBnng2osBz1wmk9Bz2w-ssBj34-osB2pxBq2xBy5wm4Pzug78yBjvg78zB1RtDmrg2wWmzg2wXqzomwXumg4s1Bm2g40fruoos1Bi74o4PtFmtg20Wm1g20Xq1om0Xi94q4PtJq5om4XtR9C2qg0we2yg0wf6yokwfy6wo4Pob-kZy8hB3qg0s0B2sg00e3yg0s8B20g00f7yoks8B60ok0fz6wss8BorCm5g24X9C2qg0we2yg0wf6yokwfy6wo4Pob-kZy8hB3qg0s0B2sg00e3yg0s8B20g00f7yoks8B60ok0fz6wss8BorCr5omo-BtRm5g28yB9C2qg0we2yg0wf6yokwfy6wo4Pob-kZy8hB3qg0s0B2sg00e3yg0s8B20g00f7yoks8B60ok0fz6wss8BorCv4git-Bn5g2o-B9C2qg0we2yg0wf6yokwfy6wo4Pob-kZy8hB3qg0s0B2sg00e3yg0s8B20g00f7yoks8B60ok0fz6wss8BorCy8R-kpB2sg00e20g00f60ok0fntg2o1Bn1g2o9Br1omo9Bj94so9BorCulRy6R-ihBi9hBumgixd2qg0we2yg0wf6yokwfnrg2o0Bmtg20Wnzg2o8Bm1g20Xrzomo8Bq1om0Xm2g40Xruooo1Bj74so8Bob3yg0s8B30g0s9Bnzg2o8Bn1g2o9BtDmrg2wWqzomwXumg4s1Bn2g4s9Bruoos1Bi74o4PtFmtg20Wq1om0Xi94q4PtJq5om4XtRm5g28yB9C2qg0we6yokwfy6wo4Pob-kZy8hB3qg0s0B2sg00e7yoks8B60ok0fz6wss8BorCn5g2o-BshntBr5omo-BtRm5g28yB9C2qg0we6yokwfy6wo4Pob-kZy8hB3qg0s0B2sg00e7yoks8B60ok0fz6wss8BorCv4git-Bn5g2o-B9C2qg0we6yokwfy6wo4Pob-kZy8hB3qg0s0B2sg00e7yoks8B60ok0fz6wss8BorCy8R-kpB2sg00e60ok0fntg2o1Br1omo9Bj94so9BorCulRy6R-ihBi9hBumgixd2qg0we6yokwfnrg2o0Bmtg20Wrzomo8Bq1om0Xn2g4o9Bruooo1Bj74so8Bob"

theorem full_spans : spansAll full := by
  unfold spansAll
  decide +kernel

theorem checked8 : verify (leaf8 full keys catalogue) tree initial8 = true := by
  decide +kernel

theorem covers8 (v : I → Ququart.Local.Vec) (hv : valid8 v) (hb : ¬ successful v) (hm : canonical v keys) :
    accounted catalogue v :=
  certify8 full_spans checked8 v hv hb hm

end Ququart.Coverage

/- Catalogue -/
namespace Ququart.Coverage
open Ququart.Algebra Ququart.Local

/-- Every ordered failed pair of complex bases, including shared-ray and
shared-plane configurations, has an old-chart record up to the two-block
action. This has no assumption on any search or external classifier. -/
theorem positive (c : Chart) (hc : valid c) (hb : ¬ good c) :
    ∃ (p : I ≃ Slot) (f : Bool), orientation p f ∧
      ∃ z ∈ oldCases, realizes z.mask (c ∘ p) := by
  obtain ⟨p,f,hp,m,hm,hv⟩ := coverage_transfer covers8 c hc hb
  rcases List.mem_append.mp hm with hx | hx
  · exact (excluded m hx _ hv).elim
  · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hx
    exact ⟨p,f,hp,z,hz,hv⟩

/-- Here one can also request the actual reference crossing and the
certified old signed ratios, with signs in the relabelled coordinates. -/
theorem positive_signed (c : Chart) (hc : valid c) (hb : ¬ good c) :
    ∃ (p : I ≃ Slot) (f : Bool), orientation p f ∧
      ∃ z ∈ oldCases, realizes z.mask (c ∘ p) ∧
        z.ref.hit (c ∘ p) z.ref.u ∧
        ∀ i, z.ref.hit (c ∘ p) i → z.ref.agree (c ∘ p) i (half i) := by
  obtain ⟨p,f,hp,z,hz,hv⟩ := positive c hc hb
  exact ⟨p,f,hp,z,hz,hv,oldCases_sound z hz _ hv⟩

theorem old_length : oldCases.length = 343 := by decide +kernel

end Ququart.Coverage

/- ExtraData -/
namespace Ququart.Algebra
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
def moreCases0 : List Extra := records 3 "9-f---_Pb9-Jjbce_07nAiVjABCB1gZFPMKu3r9PmqjhiHT9YqAQDZPBwE4JZF3xQxwo4Om671-HT9YqAQDZOBwEoJZFPMKu3r9Pm671-HT9YqAQDZPBwE4JZDPNn_3f-vX75Pc3r9etAQDZNBwEYJZDPNn_3f-vXrjBj3r9etAQDZNBwEYJZDPNn_3f-vX77P_3r9etAQDZNBwEYJZHLNv33_enf77dMzvd-tAQDZNBwEYJZHPNv_3_4mfrhDjzvd-tAsesABUB2gZHLNv33_enfrhDjzvd-tAQDZNBwEYJZHLNv33_enf77fvzvd-tAQDZNBwEYJ9-ff_9_e_937933-71fvAQDZEHQI1QQIjRQIGOgEYNwECVwEmQAFlN9-b_39_v_937d_3-71fvAQDRFHQITRQI2QQIoNwEkUwEIJwEiRAFWN9-f_39_v_937d_3-71fvAQDRFHQITRQI2QQIoNwEkUwEIJwEiRAFWN9-b______9v9fkN-32_2AIDROBQIoN9-7______9v9fkN-32_2AIDROBQIoN9-f___7__9v9f8f-32_2AIDROBQIoN9-f__9___9v9f8f-32_2AIDROBQIoN9-f______9v9f8f-32_2AIDROBQIoN9-_______9v9f8f-32_2AIDROBQIoN9-f___7__9v9_nt-32_2AIDROBQIoN9-f__9___9v9_nt-32_2AIDROBQIoN9-f______9v9_nt-32_2AIDROBQIoN9-_______9v9_nt-32_2AIDROBQIoN9-f______9v99_3-32_2AIDROBQIoN9-_______9v99_3-32_2AIDROBQIoN9-7______9v9-_3-32_2AIDROBQIoN9-_______9v9-_3-32_2AIDROBQIoN9-f___7__9v9__3-32_2AIDROBQIoN9-f__9___9v9__3-32_2AIDROBQIoN9-b______9v9__3-32_2AIDROBQIoN9-f______9v9__3-32_2AIDROBQIoN9-7______9v9__3-32_2AIDROBQIoN9-_______9v9__3-32_2AIDROBQIoN9-b______9v99_7-32_2AIDROBQIoN9-f______9v99_7-32_2AIDROBQIoN9-7______9v99_7-32_2AIDROBQIoN9-_______9v99_7-32_2AIDROBQIoN9-_______9v9-_7-32_2AIDROBQIoN9-f___7__9v9__7-32_2AIDROBQIoN9-b______9v9__7-32_2AIDROBQIoN9-f______9v9__7-32_2AIDROBQIoN9-7______9v9__7-32_2AIDROBQIoN9-_______9v9__7-32_2AIDROBQIoN9-f__9___9v99__-32_2AIDROBQIoN9-b______9v99__-32_2AIDROBQIoN9-f______9v99__-32_2AIDROBQIoN9-7______9v99__-32_2AIDROBQIoN"
theorem moreCases0_ok : moreCases0.all Extra.ok = true := by decide +kernel
def moreCases1 : List Extra := records 3 "9-_______9v99__-32_2AIDROBQIoN9-7______9v9-__-32_2AIDROBQIoN9-_______9v9-__-32_2AIDROBQIoN9-f___7__9v9___-32_2AIDROBQIoN9-f__9___9v9___-32_2AIDROBQIoN9-b______9v9___-32_2AIDROBQIoN9-f______9v9___-32_2AIDROBQIoN9-7______9v9___-32_2AIDROBQIoN9-_______9v9___-32_2AIDROBQIoN9-b__9____v9fkN_3-_2AgFaJFQITRQI4QgEFOwEkUAF4U9-b__9____v9__3_3-_2AgFaJMQITRgE2ggE1QgEjVwEkUAFWNAFlhgFHKgF4RCB1YiBXRkBzJ9-b__9____vd_b-_3-_2AgFaJMQI1QQIjRgE2UwECVwEkgAFlNQFkgyAUYyARZyAFhSBGODBoJ9-b__9____vtj___3-_2AgFaJMQITRQI2QgE1ggEjVwEkUAF1gAFWNyABZyAVYyAUhSBoNDBGK9-b__9____v99___3-_2AgFaJMQITRgE2ggE1QgEjVwEkUAFWNAFlhgFHKgF4RCB1YiBXRkBzJ9-b__9____v9____3-_2AgFaJMQITRgE2ggE1QgEjVwEkUAFWNAFlhgFHKgF4RCB1YiBXRkBzJdHv_-_9__-7tjih_9-v3AsesABUB2gdHv_-____-7tjih_9-v3AsesABUB2gVHv7_vv_-_79W9-_9-v3AZERODQIjRQI4QBBoNVHv7_vv_-_79W9__9-v3AZERODQIjRQI4QBBoNdHv_-_9__-9tDjh_--33AsesABUB2gNHv3_vd_9_99tc__--33AaFRODgEjVgE4USBoNNHv3_vd_9_99t8__--33AaFRODgEjVgE4USBoNdHv_-_-__M_Njjhm_283AsesABUB2gdHOvvt-73N_Njjhm_283AgHjBBAF3g9-ff___739_9fnt-_2_3AIDROBQIoN9-f____739_9fnt-_2_3AIDROBQIoNdH__-____8_9-_--_2_3AIDROBQIoNdH__e____8_99f_-_2_3AIDROBQIoNdH__-____8_99f_-_2_3AIDROBQIoNZF3xQx3v_v3-73f3b_e7AQDZOBwEoJZHPNv_3__u3ujhi3b_e7AsesABUB2gZHPNv_3__u_ujji3f_-7AsesABUB2gZF_96_3v_u_eaW93f_-7AZFROCQIoVRBoNdHu_-9_9z7_-dfb9fv_7AQDROBgEoNdHu_-9_937_-dfb9fv_7AQDROBgEoNdHu_-9_9z7_-ffb9fv_7AQDROBgEoNdHu__8_937_-ffb9fv_7AZFRODQIjVQI4URBoNdHu_-9_937_-ffb9fv_7AQDROBgEoNdHv__-_9_7_-9_f9fv_7AQDROBgEoNdHv__-_9_7_-__f9fv_7AQDROBgEoNdHv__v_977_uiji9fv_7AsfsABUB3gZH_9u_3__6_eb-99fv_7AQDROBgEoNZH_9v_3__6_eb-99fv_7AQDROBgEoNdHv__v_977_-9f_9fv_7AsfsIWQMFawEYJQFDKwFoUAGiNAGiNAG2NAKTZAKTdhAHWRB4IRBGSSB4RCCTUTFngUB3IUFGKUJ2cUN4Z1FygFChRFGkcZH_9u_3__6_eb-_9fv_7AQDROBgEoNZH_9v_3__6_eb-_9fv_7AQDROBgEoNVHt7_7v_r3P_W8W7nf_8ArWzIHQIjVQI4UQFoNhAGOxAlYyAhhTBYYVHt7_7v_v3P_3_17nf_8AZEaODwECZwEkgDBoF"
theorem moreCases1_ok : moreCases1.all Extra.ok = true := by decide +kernel
def moreCases2 : List Extra := records 3 "VHt7_7v_r3P_3_37nf_8ArWzIMQIjhQI2UgEjVwEkUwECZwESZwEoYgFFKxAkYiBBODBVYjBIVNHv3_-d__2T_P_-7pfP9ARDROBhAoNNHv3_-d__2T_P__7pfP9ARDROBhAoNVHv7_vp67_avjCjft_r9AsfsABUB3gVHv7_-v__-b_W9-_t_v9AsesIPQIjRQI2UQI4QQIDWwECVwEkYwESZwEoUAFjVAF4YQFGOxAFSBB2UDBRhkBYUVHv7_vv_7_b_W9__t_v9AZEROCQIoRBBoNVHv7_vp67_evjDjfv_79AsfsABUB3gVHt7_6v_v3f_3-W7vf_9AhGyLKQIjhQI2UQI4QgEjVgFFKhAGOxAUJxAIJBB4YyAlFVHt7_7v_r3fvhDj7vf_9AQP0LJQIjRgE3gwEYJhA2NxAkYxAFJxACSBBjhyAXFVHt7_6v_v3fvhDj7vf_9AhGyLIQI2QgEjhwEFKxACZxAUJxAoQBB2gyAlFdHt_-799t2f_f_17vf_9AhOjIQQI2gQIjRQIjVgEzhgE3UwElYwEEKwEyVQFnNwFYJhA2QhA2NxAHhhBoQxBCOyAkFdHt__799t2f_f_17vf_9ARDROBhAoNVHt7_6v_v3f_W937vf_9AhGyLMQI2gQIjVQI4UgEDawElYwECWQFoNhA2QxACZxAUJhBoQyAlFdHt_-799t2f_f_37vf_9AhOjIQQI2gQIjRQIjVgEzhgE3UwElYwEEKwEyVQFnNwFYJhA2QhA2NxAHhhBoQxBCOyAkFdHt__799t2f_f_37vf_9ARDROBhAoNVHt7_6v_v3f_3_37vf_9AhGyLIQI2UgEjVgFFKhA2QxACZxAUJhBoQyAlFVHv7_vv973f_W9-7vf_9ARDROBhAoNVHv7_vv_73f_W9-7vf_9ARDROBhAoNVHv7_-v__2f_W9_7vf_9ARDROBhAoNVHv7_vv973f_W9_7vf_9ARDROBhAoNVHv7_vv_73f_W9_7vf_9ARDROBhAoNNHu3_8d_13z_Pfb75fP_ARDROBhAoNNHv3_-d_93z_v_f75fP_ARDROBhAoNNHv3_-d_93z_P__75fP_ARDROBhAoNVHv7_-v__61_3e_96vX_AQDROBgEoNVHv7_-v__61_1f_96vX_AQDROBgEoNVHv7_-v__61_3-_96vX_AQDROBgEoNZHPNv_3__u3vjhj37_e_AsesABUB2gVHv7_vp67_6vjijf9_r_AsfsABUB3g98ueN3_f-f9_-X1v-_1_AQGZMHQI2QQIDSgEjRgE4YwECZwEoQAFGO9-7f39_uv9-Pjb-e_37_AaEaJJQI1cQITRwE0JhA1QRBHJyAUdyA2RyAoRSBTcZHLNv337bm_vhjjz_f-_AiWjABCB2gZHPNv_3__m_vhjjz_f-_AsesABUB2gZF_9a_3v_m_faW9z_f-_ARDROBhAoNVHt7_7v9t2__3f37_f__ARDROBhAoNVHNKOqu_rNu53eUHFITnTQDZNBwEYJZHvN_-3_4y2JDihG00jnTsWjACDBlgUB2gdHv__-__4y2JjjhG307nTsesABUB2gVHNKOqu_rNu53eUHF47nTQDZNBwEYJ9-bf_9_e__3rD_7_O4wuXRFaERgE1ggE2QgEjVgEzRwEHJwEEKhA1ghATRhAXNxA4JyABZyAVYyAFFyAUhyAHSCB2NSBoNdHt_-7_9o2_7f_3_NwfvXROjAJQI2gQI4NQIDShA2QhAnNxACZxA0JBBGOhBIJdHt_-7_9o2_7-_3_NwfvXROjAJQI2gQI4NQIDShA2QhAnNxACZxA0JBBGOhBIJ9-b_39_u__77_u77OwfvXQDRFaQI1gQITRQI4NQI4NQI4ZgEjhgE1QgEXNgEXNgE2QgE3QgEDSwE0JwE0JQFIJgFIJhAWdhAFOhAjRxAIJhB0JyAFdyAUhCBHOSBxcSBYM9-b_39_v__77_u77OwfvXQDRFWQI1gQITRQI4ZgEjhgE1QgE2QgE3QgEDSQFIJgFIJhAWdhAYNhAjRxAEKhB0JyAFFyAFFyAFdyAUhCBHOSBxcSBYMZHvN__3_4-3LDijG01nvXsWjACDBlgUB2g9-ff39_-_9_7_t77OovvXZEjCBDBoE9-bf_9_e_93ri23F1tvvXZHZKQQITRQI2QQInNgE2cgEjRwEkUwEHJwEiRAFWNhA1NhA2QxAkdxAIdhBjcyAUFiBHF9-bf_9_e__3b_ZM7_tvvXRFaEJQI1cQITRQIzRQI4QgEHOwE0JBB4VRBChRBnQ"
theorem moreCases2_ok : moreCases2.all Extra.ok = true := by decide +kernel
def moreCases3 : List Extra := records 3 "9-ff39_7_9_7--vF1d3vXgNaPEQIzRQI4QAF4VhAHO9-b_39_v__77d_3-79_vXQDRFHQITRQI2QQIoNwEkUwEIJwEiRAFWN9-ff39_r_9_7d_3_79_vXaEaBByAYQ9-ff39_v_9_7d_3_79_vXIDRGHQITRQI4QhAlNxAkUxAGJxACSBBYN9-f_39_v_9_7d_3_79_vXRFRDBhA4U9-bf3__e_3_8fv_7PY2yZRDRNBhAYN9-bf3__e_3_8fkNqVe2yZRDRNBhAYN9-bf3__e_3_ceL2Rbe2yZRDRNBhAYN9-bf3__e_3_8fv_7fe2yZRDRNBhAYN9-bf3__f_3_8_u7qVe-zZRDRNBhAYN9-bf3__f_3_ceL2Rbe-zZRDRNBhAYN9-bf3__f_3_8_lN7ee-zZRDRNBhAYNdHv_-____-_9f8fZz-_AbaFROCgEoNyAoVdHv_-____-_99_f_9-_AbaFROCgEoVSBoNdHv_-____-_9-_f_9-_AbaFRODgEjVgE4USBoNdHv_-____-_9__f_9-_AbaFROCgEoVSBoNdHv_-____-_99_f_--_AbaFRODgEjVgE4USBoNdHv_-____-_9-_f_--_AbaFROChAoVSFoNdHv_-____-_9__f_--_AbaFROCgEoVSBoNdHv_-____-_d__fm_-_AbaFRODgEjVgE4USBoNdHv_-____-_99_f__-_AbaFRODgEjVgE4USBoNdHv_-____-_9-_f__-_AbaFROChAoVSFoNdHv_-____-_9__f__-_AbaFROChAoVSFoNNHOnvtf_1v_9u_6R5-1BbRDZNBxAYJ9-bf__7_39_9_-7v1-3BbRDZMBxAIJNHv3_vd_9_99P_-Z5-9BbaFROCgEoNyAoVNHv3_vd_9__9P_-Z5-9BbRDZNBxAYJVHv7__v_-z0dWd_m_--BboGyBBgFlgVHv7_vv9-__9W8f_H4t2baFRODgEjVgE4USBoNVHv7_vv9-z0tjih_9-t2bsfsABUB3gVHv7__v9_z0d1--m_-t2bsHyBDAFnhgFkg0BYU9-bf_9_-_9_tD_7_O422bQDZMBwEIJ9-bf__7-___9fkNv1-22bRDaMCwEEKxAIJ9-b__7_-_f_9fkN-3-22bQDZMBwEIJ9-bf_9_-___9d_3-_-22bQDZMBwEIJ9-bf_9_-___9d__-_-22bQDZMBwEIJNHv3_vd_9_99N8f_Hw_2baFRODgEjVgE4USBoNdHu_-99_1_79fcbZz2_2bwHRLFQI2gQI4NgE3YwEyZgFocdHv_-_9_9_79f8fZz2_2bwHRLFQI2gQI4NgE3YwEyZgFocVHv7__v_-z0Njjhm_2_2boGyBBgFlgdHv______y2tjjh_3-93bsesABUB2gdHv______y2tjjh_3--3bsesABUB2g9-b___7_3_v9_lNv_--3bjGZKJhA3gxAoVhJDWBCjJBC2UyBTgDB2hjBBJzBkg9-b___7___v9_lNv_--3bjGZKKwEmgwE4RhNXhyAEeDBoYjBYUzBhhzBGFzFIJGGXNdHv__v_79_799_f_Hw_3bIDRPBQI4NdHt_-799t-_9d_3_Nw_3bZEROChAoRBJoN9-b__7___f9Njb--32_3bZGsCNQITRQI2QgE1ggE1QgEjRwEChAFThgF0JhAThxAmghB3ISBoFiB1FVHv7_vv9-z09W9-_92_3bsfsITQI2QQIzRQI3UQI4NQIDSgEzVwECVwEoUAFzVQF3ghAnNhA3QxACZxA0JBBGOyAVQCF3UDBRh1BoQ"
theorem moreCases3_ok : moreCases3.all Extra.ok = true := by decide +kernel
def moreCases4 : List Extra := records 3 "VHv7_vv_-z09W9-_92_3bIDRPBQI4NVHv7_vv9-__9W9-_92_3baFRODgEjVgE4USBoNVHv7_vv9-z09W9__92_3bsfsITQI2QQIzRQI3UQI4NQIDSgEzVwECVwEoUAFzVQF3ghAnNhA3QxACZxA0JBBGOyAVQCF3UDBRh1BoQVHv7_vv_-z09W9__92_3bIDRPBQI4NVHv7_vv9-__9W9__92_3baFRODgEjVgE4USBoNdHv_-_9_9_799_f_-2_3bwHRLkQI2cQI2gQIjRQIjRQI4QgEzhgE2QgE2QgE3UgEzZwEyZAFodgFIdwFChhAjRhAjVxAkYxAXJxA1RxACSBBnNhBHJyAUcyAUcyARdyAGFyAGVyAYQCB2cCB2cSBnNiB1FDBYFDBFKkBxJkBxJdHv______y2Njjhm_2_3bsesABUB2g9-b__9____vNjb--_2_3bgFaBCwEkgAF1gdHv______y2tjjh_3-_3bsesABUB2gZF_96_3v_-_eb0ffTv_AdZFRODQIjVQI4URBoNZF_96_3v_u_-73fqcv_AdZFROCQIoNxAoVZF_96_3v_u_-73f_fv_AdZFROChAoVRJoNZH_9u_3__-_-6_fqc__AdZFROCQIoNxAoVZH_9u_3__-_eae_3P4e7dZFRODQIjVQI4URBoNdHv__v_977_ujhi_b_e7dsfsABUB3gZF_96_3v_-_eaW93f_e7dZFROChAoVRJoNZF_96_3v_u_-6X9qc_f7dZFROCQIoNxAoVZH_9u_3__-_eb-99f_f7dZFRODQIjVQI4URBoNZH_9u_3__-_eb-_9f_f7dZFRODQIjVQI4URBoNZHvN_-37-7_-6_f_bXl7daFrJOQI2cQIjVQIHOgEjRgE2NgE4QwECWhA2UhBXJyABhyAVgyA0ZCBoNiBTcZHvN_-3_-7_-6_f_bXl7dZFROFQIjVQI3UQI4NxA4VRBnNZHvN_-3_-7_-7_f_bXl7dZFROEhAoVRJnN1FjgFGycZHvN_-1__-3-7d_9fXl7dIDRPBQI4NZHvN__1__-3-7d_9fXl7dsesIUQIjVQIHOQI4UgEjRgEGOwElYwESRwEnQwECSAJjVQF4YhA2QhA4NxAlQBJ2UyABdyAEGDBXJDBCWlBYQZHvN_-1__-3-7f_9fXl7dIDRPBQI4NZHvN__1__-3-7f_9fXl7dsesIPQIjVQI4UgEjRgEGOwElYwEYJwEyVAJjVQF4YhA2QxAHWBJ2UTBBhTB0FlBYQdHPvv_-__E7uDji3W_z7dsesABUB2gdHv__v_9-7_--_f_H437dYFRODQIjVQI4UQFoNdHv__v_9-7_-__f_H437dYFRODQIjVQI4UQFoNdHLvv3-7bE7-9fv3L437daEROJQIjVQI4UwEYJxAlYxACWRBoNyABZyAUFyAYQNHPnv_e_7Fz-tc_3P437dRGaNIQI2UQIDWwEFKhAjVhA4YxASZxAoURBGOdHPvv_-__E7uDji3W_37dsesABUB2gVHv7_-v9-71ujji_X_77dQGZFOQIjVQI3UgE2ggEjVgE2NwEkYwEChwEXJxACZxAlYxAYRxA0VRBnNDBGGdHv__v_977_ujjiff_-7dsfsABUB3gZF_97_3v__3eaW93f_-7dwHRDCQI4YgF4cdHv__v_977_ujji_f_-7dsfsABUB3gdHLvv3-7bE7-_ev3Lo_7daERODgEjRgE4QCBoNdHPvv_-__E7uijiVfv_7dsesABUB2gZHPNv_3__u_uijiVfv_7dsesABUB2gZHvN_-3_-7_-7_f_b__7dZFRODQIjVQI4URBoNVD3Rhxuf_-b_Wsfvlf_AezX7IMQIzVQI4UwElcwEidwEWJwECWwEoYQF4NhAHOxAmcyAxhjBYcVD3Rhxuf_-b_3vfftf_AezX7IRQIzVQI4UwEkUwECdwElcwEidwElJwEWhQF4NhAHOxAkcxAGJxASRyAoFyAGeDB1FjBocVD3Rhxuf_-b_3vf_tf_AezX7INQIzhQI3UgEzVwEkYwECdwEidwEWJwEocwFFKxAkcyBBODBWczBIZ9-f_3v_-7ff_fsf7Hg28eQDZMDQIHOgE4NwEHJ9-f__v_-7ff_f8f_Hg28eQDZMCxAIJyAEG9-f_3v_-7ff_d_v_tn28eQDZMDQIHOgE4NwEHJ9-f__v_-7ff_d_v_tn28eQDZMDQIHOgE4NwEHJ9-f_3v_-7ff_d___tn28eQDZMDQIHOgE4NwEHJ"
theorem moreCases4_ok : moreCases4.all Extra.ok = true := by decide +kernel
def moreCases5 : List Extra := records 3 "9-f__v_-7ff_d___tn28eQDZMDQIHOgE4NwEHJ9-f_3v_-7ff_d_v_vn28eQDZMDQIHOgE4NwEHJ9-f__v_-7ff_d_v_vn28eQDZMDQIHOgE4NwEHJ9-f_3v_-7ff_d___vn28eQDZMDQIHOgE4NwEHJ9-f__v_-7ff_d___vn28eQDZMDQIHOgE4NwEHJVD3Rhxuf_-bf1u8vlnU9ezX7ABzBmgVD3Rhxuf_-bf3v_ftnU9ezX7AEwEidwEmgyAGejBocVHv7_vv97_f_1_f_HgW9eYFRODQIjVQI4UQFoNVHv7_-v__-f_W9_7v_v9eQGZNHQI2UQIDWgEjVgE4YwESZwEoUQFGOVHv7_vp67_evhDj7vf59esfsABUB3g9-f_3v_-7ffvhvf7HY_9eQDZEJQITZQI1ggEThgE2UwEHJQFoJhAlNxA2JyAXFVHv7_-v__-f_W9-_tf_9eQGZNHQI2UQIDWgEjVgE4YwESZwEoUQFGOVHv7_vv97_f_W9__tf_9eYFRODQIjVQI4UQFoNZHvN-v1_93P_5_f_H4_9eZFrKJQIjVQI3UwEyVQFnNQFGOhA2NxAlYxAXJRBoNVHt7_6v_u3vfWd3m__uBfjOjABDBWgVHv7_vp67_6vChj96vS-fsfsABUB3g98ueN3_b-f9_8V1L_3b-fQGZEKQI1QQIDSgETRgE4YxACVxAoQBBFOyAUUyAhRCBWN98ueN_5rqX8_fMbt1_b-fRDaMCwEEKxAIJ9-f_3_7u_9__f_v_9_2-fQDZMBwEIJ98ueN__Y2arvjf_v___-fhNjABBB1gVHt7_6v_u3vvChj96vV_fjOjABDBWgVHt7_6v9t-_vChj96vX_fhOjABBB2gdHt__699t2_Pjhjm73f_fhOjABBB2gdHt__6_9t2_Pjhjm73f_fhOjABBB2gZDPNn_3f_u3PDijm03j_fsWjACDBlgUB2gZHPNv_3__u3PDijm03j_fsesABUB2gZHvN__3__-3PDijm03j_fsWjACDBlgUB2gZHPNv_3__m_PDijm03j_fsesABUB2gZHrN-m1_d3vPDijm03n_fiXjABCB3gZDPNn_3f_u3PDijm03n_fsWjACDBlgUB2gZHPNv_3__u3PDijm03n_fsesABUB2gZHvN_-3__-3PDijm03n_fiesACCB2gDBShZHvN__3__-3PDijm03n_fsWjACDBlgUB2gZHLNv337bm_PDijm03n_fiWjABCB2gZHPNv_3__m_PDijm03n_fsesABUB2g9-f_3_7v_9__9_v_9fx_fIWrMJgE1QgEDShAWNhAjRhA4YhBEKyAYQyABWCBFO98-_n__9e7__9f3-3_3_fiNqINQIzRQI4QgETRgETRgE3QAF1gAF4NhA1QhADWyAUUCBXNDBxJUBYI9-f_3_7v_9__-_vV9_3_fIWrMNQIzRQI4QgE2cgE1QgEXNgEjRgEDSAF4ZgFkcgFCSyAUgyARhCBFO9-f_3_7v_9_f_bu_9_3_fIWrMLQITdQI1QQIjRQI2NQI3QQIDSQI4YAFHWQFkgQFyRSBEO9-f_3_7v_9____v_9_3_fIWrMIQIjRQI2hQI3QgE1QgEXhgEzRwFEKSBEOdHt__699t2_vijj93v6_fhOjABBB2gVHt7_6v_u3v_U91fNw7_fjOjABDBWg98ueN3_f-f9_8V1L_37_fQGZEKQI1QQIDSgETRgE4YxACVxAoQBBFOyAUUyAhRCBWN98ueN___uf9_8V9L_37_fjHZCCwEoQDBoc98ueN3_f-f9_8V1L__7_fQGZEKQI1QQIDSgETRgE4YxACVxAoQBBFOyAUUyAhRCBWN98ueN3__uf9_8V9L__7_fZEjCCwECSxAoQ98ueN___uf9_8V9L__7_fjHZCCwEoQDBocdHt__6_9t2_vijj93v__fhOjABBB2g"
theorem moreCases5_ok : moreCases5.all Extra.ok = true := by decide +kernel
def moreCases6 : List Extra := records 3 "98ueN3_d-brf9a-CF9Fel1XsACSBGhlBng98ueN3_d-brf9a-CF9t-l1XsACSBGhlBngZHrN-m3_e3v_5_v9X3HWnQDZFIQI2UQIDWgEoNxASZxAoURBGOyAFFyAkFZHrN-m1_f_v-5fv933HWnZFRGGgEoNwEFKxASZxAoUyAFFyAkFVHt7_7v_r3P_1f3_3uHanrWzIQQI2UQI3QQIzVgEHOwESZwEFeQF2NwFoMhAnNhAzRhA4cxAFJxAoUxBEKyABaTBWgVHt7_7v_u_v93_17nvHanqGaJTQI2UQI3QQIDWgEHOgE4UwECZwESZwE1hwEnYQFGOwFoMhAzRhAodxBEKyAWQSB4YiBXFiB1NjBHJVHt7_7v_u3v_1_39Qz_2nZEaOEQIjRQI4QgEGOBBoNVHt7_7v_r3P_1f39Qz_-nrWzIKQIjRQI4QgEGOxAkYxAFJxACSxAoUBBoNyABaTBWg9-b__9____vNjb--33_-ngFaBCwEkgAF1gJHtF_6V9t2z_reUZ5UFKpIDRPBQI4NJHNFv7X9tmz_reUzpVFKpIDRPBQI4NJHtF_7V9t2T_reU75VFKpIDRPBQI4NJHtF_7V9t2z_reU75VFKpIDRPBQI4NJHNFv7X9tmz_q-WR5WFKpIDRPBQI4NJHtF_7V9t2T_r-WZ5WFKpIDRPBQI4NJHtF_7V9t2z_r-WZ5WFKpIDRPBQI4NJHtF_6V9t2z_r-W7pXFKpIDRPBQI4NJHtF_7V9t2z_r-W7pXFKpIDRPBQI4NJHNFv7X9tmz_r-Wz5XFKpIDRPBQI4NJHtF_7V9t2T_r-W75XFKpIDRPBQI4NJHtF_6V9t2z_r-W75XFKpIDRPBQI4NJHtF_7V9t2z_r-W75XFKpIDRPBQI4NNHv3_-d__2T_vfcZ5cHOpRDROBhAoNNHv3_-d__2z_vfcZ5cHOpRDROBhAoNNHPnv_f__mz_vfczpdHOpRDROBhAoNNHPnv_f__mz_u_fR5eHOpRDROBhAoNNHv3_-d__2Tfv_fiZfHOpRDROBhAoNNHPnv_f__mzfv_fiZfHOpRDROBhAoNNHPnv_f__mz_v_fz5fHOpRDROBhAoNNHv3_-d__2T_v_f75fHOpRDROBhAoNNHu3_8d_13z_PfYZ5UNrpRDROBhAoNNHv3_-d_93z_vfcZ5UNrpRDROBhAoNNHv3_-d_93z_P_-7pXNrpRDROBhAoNNHv3_-d_93z_P_-75XNrpRDROBhAoNNHv3_-d__2T_u_-7wLK3pRDROBhAoNNHu3_8d_13zfOfbiZPK3pRDROBhAoNNHv3_-d__2TfOf_iZPK3pRDROBhAoNNHv3_-d__2zfOf_iZPK3pRDROBhAoNNHv3_-d_93zfOf_iZPK3pRDROBhAoNNHv3_-d_93z_u_f7pPK3pRDROBhAoNNHv3_-d_93z_u_f75PK3pRDROBhAoNNHv3_-d__2T_u_-75PK3pRDROBhAoNNHv3_-d__2T_P_9Z5UN7pRDROBhAoNNHv3_-d__2z_P_9Z5UN7pRDROBhAoNNHv3_-d_93z_P_9Z5cP9pRDROBhAoNNHPnv_f__mz_u_-R5eP9pRDROBhAoNNHv3_-d_93zfv_fiZfP9pRDROBhAoNNHPnv_f__mzfv_9iZfP9pRDROBhAoN"
theorem moreCases6_ok : moreCases6.all Extra.ok = true := by decide +kernel
def moreCases7 : List Extra := records 3 "NHv3_-d_93z_v_f75fP9pRDROBhAoNNHv3_-d_93z_P__75fP9pRDROBhAoNNHv3_-d__2T_P_9Z5cP_pRDROBhAoNNHv3_-d__2z_P_9Z5cP_pRDROBhAoNNHv3_-d_93z_P_9Z5cP_pRDROBhAoNNHPnv_f__mz_u_-R5eP_pRDROBhAoNNHv3_-d_93zfv_fiZfP_pRDROBhAoNNHPnv_f__mzfv_9iZfP_pRDROBhAoNNHv3_-d_93z_v_f7pfP_pRDROBhAoNNHv3_-d_93z_P__7pfP_pRDROBhAoNNHu3_8d_13z_Pfb75fP_pRDROBhAoNNHv3_-d_93z_v_f75fP_pRDROBhAoNNHv3_-d_93z_P__75fP_pRDROBhAoNRHuJ_8n-261_TfYZ6kGMqIDRPBQI4NRHuJ_9n-261_TfY96lGMqIDRPBQI4NRHuJ_9n-261_TfbZ6mGMqIDRPBQI4NRHuJ_9n-261_Rfb9anGMqIDRPBQI4NRHuJ_8n-261_Tfb9anGMqIDRPBQI4NRHuJ_9n-261_Tfb9anGMqIDRPBQI4NRHuJ_8n-261_Rfb96nGMqIDRPBQI4NRHuJ_9n-261_Rfb96nGMqIDRPBQI4NRHuJ_8n-261_Tfb96nGMqIDRPBQI4NRHuJ_9n-261_Tfb96nGMqIDRPBQI4NVHv7_-v__61_3fcZ6sHOqQDROBgEoNVHv7_-v__61_1_f9avHOqQDROBgEoNVHv7_-v__61_3_f9avHOqQDROBgEoNVHv7_-v__61f3_fkqvHOqQDROBgEoNVHv7_-v__61_1_f96vHOqQDROBgEoNVHv7_-v__61_3_f96vHOqQDROBgEoNVHv7_vv9-71f1--kqvFeqQDROBgEoNVHv7_vv9-71_1f_96nWtqQDROBgEoNVHv7_-v__61_1f_9wrX7qQDROBgEoNVHv7_-v__61_1f_96vX7qQDROBgEoNVHv7_vv9771_1_f9whW9qZEaNDQJ4QAKTRDBYFVHv7_-v__61f1--kqvV_qQDROBgEoNVHv7_-v__61_1f_9wrX_qQDROBgEoNVHv7_-v__61_1f_96vX_qQDROBgEoNZHvN_-1__-3_7fcZ70HOrIDRPBQI4NZDPNn_3f_u3_5Pc3r1HOrsWjIFAJjVAJ4UCBGODBlYUB4YZHvN__3__-3_7fc_71HOrsWjIFAJjVAJ4UCBGODBlYUB4YZDPNn_3f_u3_6vfRb2HOrsWjIJgEjRgE4QAJjVAJ4UhAGOyAUYyABhDBlYUB4YZHvN__3_4-377_fZ72HOrsWjIIgEjRgEGOgE4QAJjVAJ4UyAGSDBlYUB4YZHvN__3__-3_7_fZ72HOrsWjIIgEjRgEGOgE4QAJjVAJ4UyAGSDBlYUB4YZHvN__3_4-375_f_b3HOrsWjIFAJjVAJ4UCBGODBlYUB4YZHvN__3__-3_5_f_b3HOrsWjIFAJjVAJ4UCBGODBlYUB4YZHvN_-3_4y256_f_b3HOrsWjIFAJjVAJ4UCBGODBlYUB4YZHvN__3_4-376_f_b3HOrsWjIFAJjVAJ4UCBGODBlYUB4YZHvN__3__-3_6_f_b3HOrsWjIFAJjVAJ4UCBGODBlYUB4Y"
theorem moreCases7_ok : moreCases7.all Extra.ok = true := by decide +kernel
def moreCases8 : List Extra := records 3 "ZHvN_-3_4y257_f_b3HOrsWjIFAJjVAJ4UCBGODBlYUB4YZHvN__3_4-377_f_b3HOrsWjIFAJjVAJ4UCBGODBlYUB4YZHvN_-1__-3_7_f_b3HOrIDRPBQI4NZHvN__3__-3_7_f_b3HOrsWjIFAJjVAJ4UCBGODBlYUB4YZHvN_-3_4y255_f_r3HOrsWjIFAJjVAJ4UCBGODBlYUB4YZHvN__3_4-375_f_r3HOrsWjIFAJjVAJ4UCBGODBlYUB4YZHvN_-1__-3-5_f_r3HOrIDRPBQI4NZHvN_-1__-3_5_f_r3HOrIDRPBQI4NZHvN__3__-3_5_f_r3HOrsWjIFAJjVAJ4UCBGODBlYUB4YZHvN__3_4-376_f_r3HOrsWjIEAJ2gDBFKUB2IkBoUZHvN__3__-3_6_f_r3HOrsWjIFAJjVAJ4UCBGODBlYUB4YZHvN_-3_4y257_f_r3HOrsWjIFAJjVAJ4UCBGODBlYUB4YZHvN__3_4-377_f_r3HOrsWjIFAJjVAJ4UCBGODBlYUB4YZHvN_-1__-3_7_f_r3HOrIDRPBQI4NZHvN__3__-3_7_f_r3HOrsWjIFAJjVAJ4UCBGODBlYUB4YZHvN_-3_4y255_f_73HOrsWjIFAJjVAJ4UCBGODBlYUB4YZHvN__3_4-375_f_73HOrsWjIFAJjVAJ4UCBGODBlYUB4YZHvN_-1__-3_5_f_73HOrIDRPBQI4NZHvN__3__-3_5_f_73HOrsWjIFAJjVAJ4UCBGODBlYUB4YZHvN_-3_4y256_f_73HOrsWjIFAJjVAJ4UCBGODBlYUB4YZHvN__3_4-376_f_73HOrsWjIFAJjVAJ4UCBGODBlYUB4YZHvN__3__-3_6_f_73HOrsWjIFAJjVAJ4UCBGODBlYUB4YZHvN_-3_4y257_f_73HOrsWjIFAJjVAJ4UCBGODBlYUB4YZHvN__3_4-377_f_73HOrsWjIFAJjVAJ4UCBGODBlYUB4YZHvN_-1__-3_7_f_73HOrIDRPBQI4NZHvN__3__-3_7_f_73HOrsWjIFAJjVAJ4UCBGODBlYUB4YZHvN__1_9_X_5f__b3HeroGZKIQI2UQIzVQIHOQI4UgEjVwEnUQF2NQF4YZHvN__1_9_X_7f__b3HeroGZKIQI2UQIzVQIHOQI4UgEjVwEnUQF2NQF4YdHv__-__4y25--__b3fvrsesIaQIjRQI2UQI4NQI4QQIDWgE2QgE2QgEnNgEDSwE1JwECSAFjVhAjRxAkYxASZxAIJxAIVBB4YRBGOyAUgyAlRCB2UCBGODBBWkBCGkBoUdHv__-__4y25d___r3fvrsesIXQIjRQI2UQI4NQI4QQIDWgE2QgEnNgEDSwEkYwESZwEIJwE1JwEIVAFjVAF4YQFGOxACSyAlRyAYQCB2UCBGODBRhkBoUdHv__-__4y2Jjhjm73fvrsesABUB2gZD3xgx0c-vX76v_vrPazrYFZCBwEoUZD3xgx0c-vX76vf_rPazrYFZCBwEoUZD3xgx0c-vX76v__rPazrYFZCBwEoU9-bf3_7_393beL2Rb-e7rRDRNBhAYNZHPNv_3__u3vjhi3b_f7rsesABUB2gZHPNv_3__u3vjBj3r9d9rsesABUB2g9-bf_9_e__3rj9N_b_d9rRFaMCgMIVSBIFZHPNv_3__u3vjBj3r9f9rsesABUB2gdHv______y2tjhj_79d_rsesABUB2gZHPNv_3__u3vjhj37_d_rsesABUB2gdHv______y2tjhj_79e_rsesABUB2gZD3xgx0c-vX77vfvr_e_rYFZKHwElQwEWJxAlgxASRxAoJyAGFTBEGZF_97_3v__3eaW937_e_rwHRDCQI4YgF4cdHv______y2Njhjm73f_rsesABUB2gdHv______y2tjhj_79f_rsesABUB2gZHPNv_3__u3vjhj37_f_rsesABUB2gVD3Rhxuf_-b_1Pc3ttHOtzX7IKQIzRQI4QgEHOxAkcxAGJxACSxAoYBB4NyABejBXg"
theorem moreCases8_ok : moreCases8.all Extra.ok = true := by decide +kernel
def moreCases9 : List Extra := records 3 "VD3Rhxuf_-b_3vfftvHOtzX7ILwEkUwEidwElJwEWhxAlgxAGJxASRyAoFyAGeTBEGjBocVD3Rhxuf_-b_3vf_tvHOtzX7IOQIzhQI3QwECVwEkYwEidwEWJwEochAzRxAlQxBEKyBxgDBWcDBXFzBIZ9-f_3__-f_77fntqd-GWtQDZMBwEIJ9-f___7-f_77fnt_9-GWtQDZMBwEIJ9-f____-f_77fnt_9-GWtQDZMBwEIJ9-f___7-f_77f_vqd_GWtQDZMBwEIJ9-f____-f_77f_vqd_GWtQDZMBwEIJ9-f_3__-f_77d_v_t_GWtQDZMBwEIJ9-f____-f_77d_v_t_GWtQDZMBwEIJ9-f___7-f_77f_v_t_GWtQDZMBwEIJ9-f_3__-f_77f_v_t_GWtQDZMBwEIJ9-f____-f_77f_v_t_GWtQDZMBwEIJ9-f_3__-f_77d_v_9_GWtQDZMBwEIJ9-f____-f_77d_v_9_GWtQDZMBwEIJ9-f_3__ObV78d_v_9_GWtQDZMBwEIJ9-f___7-f_77f_v_9_GWtQDZMBwEIJ9-f_3__-f_77f_v_9_GWtQDZMBwEIJ9-f____-f_77f_v_9_GWtQDZMBwEIJ9-f_3_7_f_77__v_t_HWtZWrIVQI2QQIzRgETRgE3QwEmUwEyVhA1QhAlNhAWhhAjRxAnQBB2NhBEKhBINyARZyAxRyAXUCBXNSBIFSBEOTB2J9-f_3_7_f_77-_vV9_HWtZWrIZQI2QQIzRgETRgE3QgE4UgEDewEmUwEyVwFIJhA3ghA1QhAlNhAWhhAjRhAzRxAnQBB2NhBEKhBINxBEKyARZyARhyAXUSBIFTB2J9-f_3_7_f_7b_bu_9_HWtZWrIYQITZQI1QQI2QQIzRgETRgE3QwEmUwEyVhAlNxAChxAmgxAnQBB2NBBoNBBGWRBkgRBiRyARZyAxRyAXUCBXNSBIFSBEOTB2J9-f_3__PbV789_v_9_HWtYPqMDwJINhQXhyBEG9-f_3_7_f_77__v_9_HWtZWrIVQI2QQIzRgETRgE3QwEmUwEyVhA1QhAlNhAWhhAjRxAnQBB2NhBEKhBINyARZyAxRyAXUCBXNSBIFSBEOTB2JVHv7_vp67_6vjih_9-rntsfsABUB3gdHu_-99_1_79ffY99VtrtwHRLFQI2gQI4NgE3YwEyZgFocdHv_-_9_9_79_fc99VtrtwHRLFQI2gQI4NgE3YwEyZgFocdHv_-___4677-_-_9WtrtIDRPBQI4NVD3Rhxuf_-bfWN_3tVsztzX7ABzBmgVD3Rhxuf_-bf3v_ftXsztzX7AEwEidwEmgyAGejBoc9-b_39_u__7b_T6_grv1tQDRNBgEYN9-b_3_7v__77_lNqduv1tRDRNBhAYN9-b_39_v__77d3__9vv1tQDRNBgEYNdHPvv_-__E7ujCj3t9r9tsesABUB2gVHv7_vp67_6vjCj_t_r9tsfsABUB3gdHLvv3-7bE7-d_v3w6v9taEROFQIoRBBoNDJGWjFIVDGkVdHPvv_-__E7ujCj3t9v9tsesABUB2gdHv_-_9_9_799_f99_v9twHRLfQI2gQIjRQIzRQIzRQI3UQI4QQI4QgE3ggE2UgEzVgEzVgE3YwEyZgFocwFFKhA3QhADexAkYxAXRxACSBB2NBBoNBBoNxBIJyAVcyAGFyAkVyABSSB2NDBFGDBYJVHv7_vp67_6vjij_9_r_tsfsABUB3g9-f_3_7_f_7beb-V9_u_tZWrACxAmgyARhdHLvv3-7bE7-f_u3wqv_taERODgEjRgE4QCBoNdHPvv_-__E7uiijV9vv_tsesABUB2g98-_n__9e_8__ev0u9FWuYEROCQIoNwEoR98-_n__9e_9__ev0u9FWuYEROCQIoNwEoR98-_n__9e_8_-Gt7e-FWuYERODQIjRQI4QAFoN98-_n__9e_9_-Gt7e-FWuYERODQIjRQI4QAFoN98-_n__9e_9__evf-_FWuYERODQIjRQI4QAFoN98-_n__9e_8f9auv-_FWuYEROCgEoRAJoN98-_n__9e_9f9auv-_FWuYEROCgEoRAJoN"
theorem moreCases9_ok : moreCases9.all Extra.ok = true := by decide +kernel
def moreCases10 : List Extra := records 3 "98-_n__9e_8__ev_-_FWuYERODQIjRQI4QAFoN98-_n__9e_9__ev_-_FWuYERODQIjRQI4QAFoN98ueN__7uf9d_J2kO9DauRDaMByAIF98ueN_5rqX8f_J2kO9DauRDaMByAIF98ueN__7uf9f_J2kO9DauRDaMByAIF98ueN_5rqX8__d3v--DauRDaMCyAIVyEEW98ueN__7uf9__d3v--DauRDaMByAIF98ueN3__uf9f_L2kO9HauZEjKJgE1QgEjRgEGOwEChhAYNxAkgyABVyAWQCBlN98ueN3__uf9_9f3L-_HauZEjKKgJIVAKkVRBIJCB3ECBWhCB1FDFFaUBhNECjYFCUI98ueN3__uf9_-X1v-_HauZEjKLQITRQI2QgE1QgEjRwECZAFGOxAkUBBYNyABVyAWQCBlN98ueN3__uf9__f3v-_HauZEjKLQITRQI2QgE1QgEjRwECZAFGOxAkUBBYNyABVyAWQCBlN98ueN3_b-f9_8V9L-_DeuQGZMFwEIZgFIJkBxckFHOGCTQ98ueN3_f-f9_9f_L-_HeuQGZMDQI2gQIjRgFIJ98ueN3_b-f9__evvwi2tuQGZMFQI2cQIjRQIHOgE4ZgFHJ98ueN3_f-f9__evvwi2tuQGZMFQI2cQIjRQIHOgE4ZgFHJ98ueN3_b-f9_9f3L-n2tuQGZMFQI2cQIjRQIHOgE4ZgFHJ98ueN3_f-f9_9f3L-n2tuQGZMFQI2cQIjRQIHOgE4ZgFHJ98ueN3_f-f9_9f_L-n2tuQGZMFQI2cQIjRQIHOgE4ZgFHJ98ueN3_b-f9_-Gtvwa3zuQGZMHQI2QQIDSgEjRgE4YwECZwEoQAFGO98ueN3_f-f9_-Gtvwa3zuQGZMHQI2QQIDSgEjRgE4YwECZwEoQAFGO98-_n__9e_9__f__w7z7uYERODQIjRQI4QAFoN98-_n__9e_8_9f_0u937uYEROCQIoNwEoR98-_n__9e_9_9f_0u937uYEROCQIoNwEoR98ueN3_f-f9__evvw6z_uQGZMDQI2gQIjRgFIJ98ueN___uf998V9L-_z_ujHZCCwEoQDBoc98ueN3__uf9_8V9L-_z_uZEjCCwECSxAoQ98ueN___uf9_8V9L-_z_ujHZCCwEoQDBoc98ueN3_f-f9__evvw63_uQGZMDQI2gQIjRgFIJ98-_n__9e_8_9f30u93_uYEROCQIoNwEoR98-_n__9e_9_9f30u93_uYEROCQIoNwEoR98-_n__9e_8_9f_0u93_uYEROCQIoNwEoR98-_n__9e_9_9f_0u93_uYEROCQIoNwEoR9-f---_Nb9-5--vVf_FWvRDZMBxAIJdHu_-9_9z7_e9-6m_-FcvQDRGaQI2cQIjVgEjVgEjVgE2NgE3QgEDSgE4UgE4UwEFJhA2UxA0JhBXJyAkdyAXFyA1RyA1RyAGVyAGVyAYQyABWyABWCBHOSBoNSBoNiBTcdHu_-9_937_e9-6m_-FcvQDRGUQI2QQIjVQI3QQIDSgEjRgE2UgEzRgE4QwEFJAFHagFkggFyRhA4YhBXJyAGFyAkdyABSCB4NiBTciBFGdHv__v_977_ujjh__-7nvsfsABUB3gVHv7_vp67_evjjh__-7nvsfsABUB3gNHu3_8d_1___PfYf_89rvzPaIGwEyZwEoYxAXJxAFKyAWcjBoc98-_n__9e7_feTY3vd-tviNqABSBUg98ueN3_f-b_feTYmP9-tv1XsADSBBhSBWglBng98-_n__9e7_feTY3v9-tviNqABSBUgdHOvvt-73N_thjjz_f_vvgHjBBAF3gdHOvvt-73N_tjjj3___vvgHjBBAF3g9-7_39_uv9-__lNzfu91vYEZKIQITRQI2QQInNgE1NwEkUwEHJwEoRAFWN9-7f39_uv9___lNzfu91vYEZKIQITRQI2QQInNgE1NwEkUwEHJwEoRAFWN9-7_39_uv9___lNzfu91vYEZKIQITRQI2QQInNgE1NwEkUwEHJwEoRAFWN9-f--8_v_--e_R6fgr_1vpesACTBGhlBxg9-f---_v_---fnte_s_1vjFROIQIoNwEkUwEIJwEiRyAYRDBhgDBVgDBiV"
theorem moreCases10_ok : moreCases10.all Extra.ok = true := by decide +kernel
def moreCases11 : List Extra := records 3 "9-ff__7u_9_ri3fVfv_1vZEjKRQITZQI1gQITRQI2QQInNgE1NwEiVwEnUwECSxAkUxAGJBBThBB2URBoRyAVYyAxVTBnJ9-ff__7u_9_7_3f_fv_1vZEjKQQITZQInNQI2hgE1NwE0JwEHhwEiVwEnUwFCOxAGJxAkhxAmUhBYNyAVYyAxVTBnJdHt_-799t2fPjjhm_2_3vhOjABBB2g9-ff39_-_9_b_J27fu_7vZEjCBDBoE9-ff39_7_9_b_L27fu_7vgNaHUQI1QQIjRwECVAFlNAFWdAFlhhAWNxACVxAkgBBjdBB2gyAVYyAHFyA0VDByFDBhVDBnUTBnJTB2RkBHGZHLNv337bm_vijiVfv_7viWjABCB2gZHPNv_3__m_vijiVfv_7vsesABUB2g9-ff__7-_9_79_f_ff59vZEjKQQI1cQIThQInNQI2hwE0JwEHhwEiVwFFOhA4UhADaxAoQRBGKhBYJyAVYyAxVTBnJ9-ff__7-_9_99_f_ff59vIWjNGQFGOxAGhxAkVBClNDFFKTBGGZHPNv_3__u_ujDj3v979vsesABUB2gZHPNv_3__m_vjDj3v979vsesABUB2gZHLNv337bm_vjDj3v999viWjABCB2gZHPNv_3__m_vjDj3v999vsesABUB2gZHPNv_3__u_uhDjzvd_9vsesABUB2gVHt7_6v9t-_vhDj7vf_9vhOjABBB2gZHPNv_3__u_ujDj3v9_9vsesABUB2gZHLNv337bm_vjDj3v9_9viWjABCB2gZHPNv_3__m_vjDj3v9_9vsesABUB2g9-ff__7-_9_7-_fVf__9vZEjKRQITdQI1ggE2cgEjVwEiVwEnUwECSQF4ZgFlcgFCWxAGJxAkhxAmUhBYNyAVYyAxVTBnJ9-ff__7-_9_9-_fVf__9vIWjNLQITdQI1ggE2cgEjVwEkUwEHJwECSQF4ZgFlcgFCWDBFK9-bf__7-___9_9N_f__9vRDaMByAIF9-ff__7-_9_rj_f_f__9vZEjKUQITZQI1cQI2QQInNQIzRwECVwE0JwEiVwEnUAF1gAFzVQFHSxAkUxAGJBBThBB2URBoRyAVYyAxVTBnJ9-ff__7-_9_tj_f_f__9vIWjNJBNXZBN4ZRBGSBClJBC2JBCnRBK1RDBYFDBFK9-ff__7-_9_7__f_f__9vZEjKMwE2VhMUdxAnUxBjQxByUyABZDBhVDBYcTB2RTFEejBUIDGFd9-ff__7-_9_9__f_f__9vIWjNGwQYdQR4ZgFFewNYRASXZDBFKVHv7_vp67_evhjj7_f5_vsfsABUB3gdHt_-799t2fvijj9_t6_vhOjABBB2g98ueN3_f-b__8V1L_37_v1XsIfQITdQI1QQI1QQI4NQIDSgETZgE1cgETRgETRgE2QgEnNgEDSgE4YwEkYAF1YQFyZgFnggFyRhA1QxACVxAoQBBFOyAUUyAhRyAhRCBWNCBWNCBDWSBXQUBmc2BIVZHPNv_3__u_uijjV_v9_vsesABUB2gZHPNv_3__m_vijjV_v9_vsesABUB2gdHv_-_-__M_thjj7_d__vsesABUB2gdHv_-_-__M_tijj9_t__vsesABUB2gZHPNv_3__u_uijjV_v__vsesABUB2gZHLNv337bm_vijjV_v__viWjABCB2gZHPNv_3__m_vijjV_v__vsesABUB2gdHv_-_-__M_tjjj__9__vsesABUB2g9-7____t__8-89Bf_z7fzQNjGTQITZQI1QQI1QQI2QQI4NQIDSQIDSgEjRgEXZgE4UwECVwEoQAFFOgF0JxACVxAmUxA0ZBBFOhBXN9-f---_t__8-899Bz07fzpG0CCgFCShBoU9-7____t__8-fv_ft37fzQNjGZQIThQI3QQI4ZgE1NgEjRgEXZwEIJgF0JhATRhA2QhAFaxAkUBBGOBBoVBB3URBnJRB2RRBCShBIJyAUdyAFhyA2RyAoRSBTcSBBO9-7____t__8-_v_ft37fzQNjGhQITdQITdQI1gQI3QQI4NQIHagE2QgE1ZQFoJQFoJgFHJhATRhAFOhAjRhAYZxAkUxAHJBBGOBBoVBB3URB2JRB2RRBCShBEKyAFFyAFdyAUhyA2FyAnRyAoFyAGSSBxcSBYM9-7____t__8-f__ft37fzQNjGXQIDSgUGeAFnhwFlYAGCdhA3QxQWdxQWdxQFeBBzZxJ0UDFlYDFodDFodDJoVDJHWzFWRzFWRzFCSUN4ZkBBeEOXZ1BWQ9-7____t__8-___ft37fzQNjGMgUGegFHJwJGWBNoVyFGSkBhckFXhFG0Z2BVg2BCGHCWFHGiR9-7____t__8Ojb-e_37fzQNjGUgEXZwFkgwF2gwFGJwJGNwJGWhA1RhQ1hxA0ZxBihiBHGCCWFDBXgzBBhzBBhzBGG2BVI2BoUHCUNHGjV9-f---_t__8-899Bz87fzpG0CCgFCShBoUVD3Rhxuf__a_3O_Hl97fzRDaOByAoFVHv7__v9-z09U99f_z7_zQGZFFQIHOgEjVgE2NgE4YwEXJdHv______y2NjjjG317_zsesABUB2gVHNru7u_vN_dWd3EiVsb00X1AHQIzRQI4QhAHaBB4ZhBkciBRhkBXg"
theorem moreCases11_ok : moreCases11.all Extra.ok = true := by decide +kernel
def moreCases12 : List Extra := records 3 "NHOnvte_3N_dt86m_n0d0jHjBBDBYcdHOvvt-73N_Njhjm73Yu0gHjBBAF3gVHNru7u_vN_d3_3idz4u00X1AHSBnhyBTRyBWNyBFSyB4YyNUh2BkgVHNru7u_vN_d3_1idjU900X1AISBnFiFThiF3gyFlhyRWh0BWJ1BkgHKWRVHNru7q9tM_d3_3idjU900X1ARgMHaAN4ZAKjVSFjRiBXFiF3gTFmQjFShzBkgzJGWDCFZkBYNlBEK2FSN2FlQ2JIVHOUZVHNru7u_vN_d3_3idjU900X1AKgE2cgEjhwECdwEkgAFjdAF2ghBkciBXFiBBWkBYcVHNru7u_vN_d1-Wm_nU900X1AGSBnhyBThzBlg0BRh0BWg1B0gNHPnv_e_7Fzet8-m_j090RGaFFgEHOhAjVhA2NhA4YyAXFdHv_-_-__M_NjhjGz1c_0sesABUB2gVHNru7u_vN_d3_1idz8_00X1AOgE2cgEDWwECdwEkgAFjdAF2ghA2UhAoNhBkcyARZyAFGSBDaiBXFkBYcVHNru7u_vN_d3_3idz8_00X1AHSBnRiFUhiF1RyBWRkFjgkF3g2BkEVHNru7u_vN_dWd3Ei18_00X1ADhBkgiBRhkBXgVHNru7u_vN_d1-Wm_38_00X1ACiBXh2BkgdHv_-_-__M_Njjjm_38_0sesABUB2gdHOvvt-73N_Njjjm_38_0gHjBBAF3g98ueN3_f-b_f9a-CF99f11XsACSBGhlBngZFPNr-3v_v3eaW9Ek8-f2sW0ABkBlgZF_97_3v_v3-53_0s--f2pW0AChBlgiBBhZF3xQx0s6v3-53_3b_-f2pX8APgEzRwElgwEoJwECSAJzhQF3ghA3QxAlQxAWJBJ3UyABVyAkFCBzV0BFK1BIFZF_97_3v_v3eaW9z__-f2pW0AHQI4YgEDagF3IhB1JhBoUiBHFiBBSZF_97_3v_v3eaW93__-f2pW0AJwFoVAG2RhB1hxBGSBCnRkBoEkFng2BRhHCFZZF_97_3v_v3-53_3_jm12pW0AERB2hxBlgCBnhyBBhZFPNr-3r9n__73f3bnm12sWjIFAJjVAJ4UCBGODBlYUB4YZFPNr-3r_v_-53f37nm12pGaEJQI2UgEHOhAjRhA4cxASRBJjVRB2hxBlgyAHFZF_9a_3v_m_faW93_7e72RDRGMgEjRgE4QwESRwEmQAJjVAJ4UxAlJyAUUyABhDBShDBmUUBoNZF_97_3v_v3eaW93_b-_2pW0ADiBHhlBxh2BlgZF_97_3v_v3eaW93_f-_2pW0APgFlMgJ3QgJ3UwFGSwJoRRJ2hxBlhBCnYyAGhiBxVCCxZDBihkBng1BWIGKzRZF_97_3v_v3eaW93_7-_2pW0AGwRoVAGnRAG2VkBnglBxhGCFdZF_97_3v_v3eaW9z__-_2pW0AHQI4YgEDagF3IhB1JhBoUiBHFiBBSZF_97_3v_v3eaW93__-_2pW0ADhB1hiBHh2BhgVHv7_-v9-71-W9-_tf_f3QGZNEwEYZQJGOFCyYGCjUVHv7_-v9-71_W9-_tf_f3QGZNDwEYZgJFegNYdVHv7_-v9-71-W9__tf_f3QGZNDQMYZlBSgGChUVHv7_-v9-71_W9__tf_f3QGZNGQIjVwElYwEYZQFoJgFCOAGWJVHv7_vv973f_W9-_92_f3RDRGOgE4cxI0VBJ4URNHhhBnMxBihxJDVxJ4YyAxhyBYQDFFezFShEGjc1FINVHv7_vv97_f_W9-_92_f3YFRGJQIjRQI4QwECVwEkYwESZwEoUxAFSBBoNDBWFNHv3_vd_9_99tc_9f3_f3aFRGIQI4NgEjVgE3UwEYJxA1JyARdyAYUSBnNNHv3_vd_9_99tc__f3_f3aFRGIQI4NgEjVgE3UwEYJxA1JyARdyAYUSBnNVHv7_vv9_71_W9-7v3_f3QOjNIQI2UQIDWgEjVgE4YwESZwEoUQFGOxAFSVHv7_vv9_71_W9_7v3_f3QOjNOQF4RgJDewFkUwJ1YwJDSwJYZBNYdRB3QRBDSCNnViB1QyBRR0BTIEC1FVHv7_vv_-_79W9-_v3_f3ZERGJQIjVQI4UwEkUwECZwElYwECWQFoNxAYRDBlFVHv7_vv973f_W9-_9-_f3RDRGZQI2cQI2gQIjRQIjRQIjVQI4QgE2UgE4UgEDawECVwEkYgFXJhA2QhAjVxA0JxAFSBBoNhBIJyARhyAXFyA1ZSBoNiBFGiBXMDBWFNHv3_vd_9_99tc_9f__f3aFRGZQI2UQIzRQI4QQIDWgEjVgEoNgE3UwECZwEFSwEnUAFzVAF4UxACVxAkYxASZxA1JxAoURBGOyARdyAYUSBnNDBlFDBBWTBXQUB4NNHv3_vd_9_99tc__f__f3aFRGhQI2QQIjVQIjVQIDSQI4UQI4UwEkYwESZwEYJwEYRwEnQwEyVAF2NAF3UAFDWxAkUxAkUxACZxACZxAlYxAlYxACWxACWRBoNRBoNyABVyAYUDBWFDBWFDBYUTBkJTBxRUBHOVHv7_-v9-71-W9-_t__f3QGZNGQMYZQFoRQJ2QQJDSAGWdAKldVHv7_-v9-71_W9-_t__f3QGZNGQMYZQFoRQJ2QQJDSAGWdAKldVHv7_-v9-71-W9__t__f3QGZNGQMYZQFoRQJ2QQJDSAGWdAKldVHv7_-v9-71_W9__t__f3QGZNGQIjVwElYwEYZQFoJgFCOAGWJ"
theorem moreCases12_ok : moreCases12.all Extra.ok = true := by decide +kernel
def moreCases13 : List Extra := records 3 "dHv__v_977_ujih_9-om3sfsABUB3gZHvN__1_9_X_7d_7_zn33oGZKIQI2UQIzVQIHOQI4UgEjVwEnUQF2NQF4YZHvN_-1__-3_5f_9_zn33IDRPBQI4NZHvN__1__-3_5f_9_zn33jFRONgEjRgE3QgEzVgE4UwEFKxAoUyABdyAVcyABWCBnNSB4NDBSZTBUgZHvN__1_9_X_7d___zn33oGZKIQI2UQIzVQIHOQI4UgEjVwEnUQF2NQF4YZHvN_-3__-3ODihG00n33sesABUB2gZHvN_-3__-3PDihG00n33iesACCB2gDBShZHvN__1_9_X_5_f9f3n33oGZCCQI2ggFoUZHvN_-1_9_X_5__9f3n33QDZFHQI2UQIzVQIHOgEoNwESZwEnUQF2NZHvN__1_9_X_5__9f3n33oGZCCQI2ggFoUVHt7_6v9t2__W93_dz_33ROjAJQI2gQI4NQIDShA2QhAnNxACZxA0JBBGOhBIJVHv7_-v9-71-W9-7_z_33QGZFFQIHOgEjVgE2NgE4YwEXJVHv7_-v9-71_W9-7_z_33QGZFFQIHOgEjVgE2NgE4YwEXJdHv__-_9-7_--_-7_z_33pGRDCQI4URB4YVHv7_-v9-71-W9_7_z_33QGZFFQIHOgEjVgE2NgE4YwEXJVHv7_-v9-71_W9_7_z_33QGZFFQIHOgEjVgE2NgE4YwEXJdHt__699t2__d_3_r3_33hOjIQQIjRQI4QgEjRgE3UgEDWwEkYwEIJAF4YhA2QhA2NxACSyARdyAlFyAYUSBHOkBoEVHv7_-v__-bvChi9avX73sesABUB2gZH_9u_3__6_eb-97_7f93QDRGcwElJwEWdwIIVwFFKAGlMAGXNhAoNRJzRxBWJyAFGyEkdCBGGCF2ciBIdCChNCC0ZCGDZDBShDClcDCnQUFzh1Byg2BTJ2BUI2BFJHCCNHCmUHCkVdHv_-_9__-_9d__9_7f93jFROESBoRiBVgCCRZUJoNZH_9u_3__6_eb-9__7f93QDRGLgEjRgE4QwESRwElJwEmQAJjVAJ4UyAFSDBShDBmUUBoNdHv_-_9__-_9d__9_7v93jFRORgE3ggEoNwIkdBCHJBC0NBKHZyABdyBYMzBkJzFGKzRoVUJoNUJGeEGjd1NoR2F4U2NUhdHv_-_9__-_9d__9_7_93jFROGQIjRQI4UQF4QBBjVUB2EUBoNdHt_-799t2f_9f3_-2f_3hOjINQIjVQI3UwElYwEYJwEyVQFnNhA2NxAHJxACSyAkFyAYQCB2gkBhgdHu_-99_1_79dfb9f3f_3wHRLFQI2gQI4NgE3YwEyZgFocdHu_-99_1_79dfb9_3f_3wHRLFQI2gQI4NgE3YwEyZgFocZHvN__1_9_X_7d_7_zn_3oGZKIQI2UQIzVQIHOQI4UgEjVwEnUQF2NQF4YZHvN_-1__-3_5f_9_zn_3IDRPBQI4NZHvN__1__-3_5f_9_zn_3jFROEgEoRCBoVUBGKUBoNZHvN__1__-X_5__9_zn_3oWjBMQI2gQIjVQIjVQI3UQI4NgE2UgEGOwElYwEyVQFnNgFoUyABSZHvN__1_9_X_7d___zn_3oGZKIQI2UQIzVQIHOQI4UgEjVwEnUQF2NQF4YZHvN__3__-3PDijG01n_3sWjACDBlgUB2gZHvN__1_9_X_5_f9f3n_3oGZCCQI2ggFoUZHvN__1_9_X_5__9f3n_3oGZCCQI2ggFoU9-bf__7_39_ti23F1tv_3RDZMBxAIJdHt_-799t2f_9f3_-2__3hOjINQIjVQI3UwElYwEYJwEyVQFnNhA2NxAHJxACSyAkFyAYQCB2gkBhgdHu_-99_1_79dfb9f3__3wHRLFQI2gQI4NgE3YwEyZgFocdHt__699t2__d_3_r3__3hOjIUQIjhQIjRQI2UQIHOQIHOQI4QgEjVwEkYAF4YgFFKhA2NhA2NhA4YxAUJxAHJxAHJxACSyAlFiBEGkBoEdHu_-99_1_79dfb9_3__3wHRLFQI2gQI4NgE3YwEyZgFocdHLvv3_7bm___dMzvNbG5RDROBhAoNdHLvv3_7bm_f_9NidPbG5RDROBhAoNdHLvv3_7bm__f8Nz2PbG5RDROBhAoNdHLvv3_7bm___9Nz_PbG5RDROBhAoNdHt__799t2f__eU7-VtK5RDROBhAoNdHt__799t2___eU7-VtK5IDRPBQI4NdHt__7_9t2___eU7-VtK5IDRPBQI4NdHt__799t2f__eU7_VtK5RDROBhAoNdHt__799t2___eU7_VtK5IDRPBQI4N"
theorem moreCases13_ok : moreCases13.all Extra.ok = true := by decide +kernel
def moreCases14 : List Extra := records 3 "dHt__7_9t2___eU7_VtK5IDRPBQI4NdHt__7_9o2_7_-WZ7WtK5IDRPBQI4NdHt__799t2f__-WZ7WtK5RDROBhAoNdHt__799t2___-WZ7WtK5IDRPBQI4NdHt__7_9t2___-WZ7WtK5IDRPBQI4NVHt7_7v9t2__W8W7nXtK5RDROBhAoNdHt__7_9o2_7f8W7nXtK5IDRPBQI4NdHt__799t2__f8W7nXtK5IDRPBQI4NdHt__7_9t2__f8W7nXtK5IDRPBQI4NdHt__7_9o2_7--W7vXtK5IDRPBQI4NdHt__7_9t2__--W7vXtK5IDRPBQI4NdHt__7_9o2_7_-W7vXtK5IDRPBQI4NdHt__799t2___-W7vXtK5IDRPBQI4NdHt__7_9t2___-W7vXtK5IDRPBQI4NVHt7_7v9t2__W8W73XtK5RDROBhAoNdHt__7_9o2_7f8W73XtK5IDRPBQI4NdHt__799t2f_f8W73XtK5RDROBhAoNdHt__799t2__f8W73XtK5IDRPBQI4NdHt__7_9t2__f8W73XtK5IDRPBQI4NdHt__7_9o2_7--W7-XtK5IDRPBQI4NdHt__7_9t2__--W7-XtK5IDRPBQI4NdHt__7_9o2_7_-W7-XtK5IDRPBQI4NdHt__799t2f__-W7-XtK5RDROBhAoNdHt__799t2___-W7-XtK5IDRPBQI4NdHt__7_9t2___-W7-XtK5IDRPBQI4NdHt__7_9o2_7--W7_XtK5IDRPBQI4NdHt__7_9t2__--W7_XtK5IDRPBQI4NdHt__7_9o2_7_-W7_XtK5IDRPBQI4NdHt__799t2f__-W7_XtK5RDROBhAoNdHt__799t2___-W7_XtK5IDRPBQI4NdHt__7_9t2___-W7_XtK5IDRPBQI4NZF_9a_3v_m__6Xcqcd_O5RDROBhAoNdHPvv____m___fczvd_O5RDROBhAoNZF_9a_3v_m_fb0fZje_O5RDROBhAoNdHPvv____m__-_fR7e_O5RDROBhAoNdHPvv____m_f__fidf_O5RDROBhAoNdHPvv____m__f8fz2f_O5RDROBhAoNdHPvv____m____fz_f_O5RDROBhAoNVHt7_7v_r3Pf3_1idLTn5rWzAEwESZwElgyAFaTBoYZHrN-m3_e3v_7dMZzY-t5QDZNBwEYJVHt7_6v_u3vfWd3idb-t5jOjABDBWgVHv7_vv9-z0thDj7vf-t5sfsABUB3gdHt__799t2ffef3idLa35RDROBhAoNdHLvv3_7bm__-_vR7St75RDROBhAoNdHLvv3_7bm__-_uR7a_95RDROBhAoNdHLvv3-7bE7---vR7a_95aERODhAoNyABZyAUgdHLvv3_7bm__--vR7a_95RDROBhAoNdHLvv3-7bE7--_vR7a_95aERODhAoNyABZyAUg"
theorem moreCases14_ok : moreCases14.all Extra.ok = true := by decide +kernel
def moreCases15 : List Extra := records 3 "dHLvv3_7bm__-_vR7a_95RDROBhAoNdHPvv_-__E7uhDjzvd_95sesABUB2gZHLNv337bm_vhDjzvd_95iWjABCB2gZHPNv_3__m_vhDjzvd_95sesABUB2gdHLvv3-7bE7--_uR7a3_5aERODhAoNyABZyAUgdHLvv3_7bm__-_uR7a3_5RDROBhAoNdHLvv3_7bm__--vR7a3_5RDROBhAoNdHLvv3-7bE7--_vR7a3_5aERODhAoNyABZyAUgdHLvv3_7bm__-_vR7a3_5RDROBhAoNdHt__799t2ff__1idb3_5RDROBhAoNdHt__799t2ff__3idb3_5RDROBhAoNdHt_-799t2fvBjj7-d3_5hOjABBB2gdHPvv_-__E7uBjjz2f3_5sesABUB2gdHLvv3-7bE7--_uR7a__5aEROCgEoRCBoNdHLvv3_7bm__-_uR7a__5RDROBhAoNdHLvv3-7bE7---vR7a__5aEROCgEoRCBoNdHLvv3_7bm__--vR7a__5RDROBhAoNdHLvv3-7bE7--_vR7a__5aERODhAoNyABZyAUgdHLvv3_7bm__-_vR7a__5RDROBhAoNVHt7_7v_v3Pf3_1idb__5ZEaGNQI2cQIjVgE2UwEkYwEyZgFXJxACZxAkgxAFJyAYFyAhRiBXMjB0JdHt__799t2ff__1idb__5RDROBhAoNdHt__799t2ff_93idb__5RDROBhAoNdHt__799t2ff__3idb__5RDROBhAoNVHv7__v9-z0thjj73f__5QGZFLgE2ggEjVgE2NwEkYwEChwEXJhAnNxACZxA0JxAoQDBGGdHPvv_-__E7uhjjz_f__5sesABUB2gZHLNv337bm_vhjjz_f__5iWjABCB2gZHPNv_3__m_vhjjz_f__5sesABUB2gZHvN_-37-7_eZ--kkv9f6aFrBCwEShyAYU98ueN3_d-brf_Z-kOt_f61XsACSBGhlBng98ueN3_d-brf_b-kOt_f61XsACSBGhlBngZHvN-v3_-7v-7fc93hmt6pGaEIQI4UgEGOhAjRxAlYxASRBJjVRB4YyAGFZHvN_-3_-7_-5f_9_jmt6ZFRGGQI4NgEnNwE1JxASZxAoUyAlF98ueN3_d-brf_L2kONbz61XsAOgFyVhA1NhMFShM4ZRBnQhBngxBSZxRFaSBGNSNGdEGmUEGnV1BCS1BoY98ueN__42arf_L2kOt_66ZERNDhAYNxACVxAkg98-_m__9e7__9f_0ut_76QDROBgEoNdHv__v_977_uiij99vt-6sfsABUB3g98ueN3_d-brf_Z-kOt__61XsACSBGhlBng98ueN3_d-brf_b-kOt__61XsACSBGhlBngdHv__v_977_uijj9_v__6sfsABUB3gVD3Rhxuf_-b_1Pc3t9_O7zX7IKwEkUwECdwEFKxAkcxAGJxASRxAoYyABeDB1FjBXgVD3Rhxuf_-b_Wsfvl__O7zX7IMwECVwEkcwEidwEWJwEoYxACdxAmcxAEKxAlQyAxhDBXFjBYc9-_f7___7_9--_D-_79f7QNjHTQITZQI1QQI1QQI2QQIoNQIDSQIDSgEWdgEjRgE4UwECVwEoQAFFOgF0JxACVxAkdxAmUBBFOhBXNVHv7__v_-z0d1--m__9f7oGyBBgFlgVHv7_vv9_z0dWd_m__-f7QGRDBgE4YVHv7__v9-z09W9__91_f7QGZFFQIHOgEjVgE2NgE4YwEXJVD3Rhxuf__b_3P_3t9_f7hP6ILgE3YwECVwEWJAFzVwFkghAzZxAkJxAlQBB3UyBGG0BYFVD3Rhxuf__b_3u_vl__f7hP6ILgE3YwECVwEWJAFzVwFkghAzZxAkJxAlQBB3UyBGG0BYFNHu3_8d_1___PfYZ589r7zPaIGwEyZwEoYxAXJxAFKyAWcjBoc"
theorem moreCases15_ok : moreCases15.all Extra.ok = true := by decide +kernel
def moreCases16 : List Extra := records 3 "ZHvN_-3_4y2JDijm03nv7sWjACDBlgUB2gdHv__-__4y2Jjjjm_3_v7sesABUB2g9-b_3_7u__7b9S6vvPZ17iWjITQIjRQI3QgEFOgEjRgEzRgE4QwE0JwEmQwEiVwEnUAF3YhAWNhA2QyAVYyAxVyABSCB4ZTBnJkBXI9-f_3_7_f_7beL2Rb--77ZWrACxAmgyARhVHv7__v9_z0d1--m_7t87sHyBKAFjVAF4UgFkgBB2UBBzVBB3YBBDaUBodkBVckBYFVHv7__v9_z0d1--m__t87sHyBDAFnhgFkg0BYUZHPNv_3__u_ujDj3v9997sesABUB2gZHPNv_3__u_ujDj3v9_97sesABUB2gVHv7__v9_z0d1--m_7t-7sHyBKAFjVAF4UgFkgBB2UBBzVBB3YBBDaUBodkBVckBYFVHv7__v9_z0d1--m__t-7sHyBDAFnhgFkg0BYUZHPNv_3__u_ODijm03n_7sesABUB2gVD3Rhxuf_-bfWN_3t18_7zX7ABzBmgVD3Rhxuf_-bf1u8vl38_7zX7ABzBmgZHPNv_3__u_ujjj3__9_7sesABUB2gdHv______y2Njjjm_3__7sesABUB2gZHPNv_3__u_ujjj3____7sesABUB2g9-f--6_f_8-_9_DKdz_O8IDROBQIoN9-7__9_uv9__-_3-3Wtb8QNjOGgMlhyAGhiBFODBShDFoVTBkY9-___9_uv9__-_3-3Wtb8QNjOQQITZQI2QQInNQInNQIGOgETRgE1NgE1NgE4UwEkUwEHJwEHJwECSAFWNQFkJDBGG9-bf3_7_3937_u7qVm2d8RDRNBhAYN9-ff__7_39_9_-5qVn2d8IDROBQIoNtc-3v_f_-9v9PPD-_z7f8qe0AVgNHVwFChwFUhhMYZhJYRxBlYyEFSiN1hDJFazFGhzFkVkJYdlBCNlFIJ1NEa2B1g2FlMGGUJHCyYHCTZHOFZtc-3v_f_-9vNjb--_37f8qe0AQQI2QAFWhQFihAK1RAKnVAS2VxACVRBkMhBlgjBIVjRYdlByhlBHOGCCFGC0EGG1c98-_v___-9vNjb--_37f8qe0AJAFTdwNkVBB2gBBlhBOGVjBHhlByhGCTFGC1ctc-3v_f_-9v9PPDe_z_f8qe0AJiF1NiNFhjBIVjJ0VlBCOlFnM2FShGCyQGClctc-3v_f_-9v9PPD-_z_f8qe0AKQIGWgFjchB1giB1hCCRZjBHVkNYdFCSY2NFSGGyc98-_v___-9v9dfD-_z_f8qe0ALgF0ggFTdgFFhAGUZBCDdBC1cSB2hjBHh1BihGC0cHGFZ9-ff3_7u_9____D-_z_f8IDROBQIoN9-b______9v9d3_-71_f8IDROBQIoN9-f______9v9d3_-71_f8IDROBQIoN9-b______9v9d3_-_1_f8IDROBQIoN9-f______9v9d3_-_1_f8IDROBQIoN9-ff3_7u_9___u_qV2_f8IDROBQIoN9-f___7u_93Ljb--32_f8QNjOIQI2NgE1ggEXNgEjVwEChwE0JwEmQDBGG9-f___7u_9_Ljb--32_f8QNjOIQI2NgE1ggEXNgEjVwEChwE0JwEmQDBGG9-f___7u_937___-32_f8QNjOJQI2NgEXNgE1hgEjVwE0JwEHhwEmQwFygDBGG9-f___7u_9_7___-32_f8QNjOJQI2NgEXNgE1hgEjVwE0JwEHhwEmQwFygDBGG9-f___7__9v9f3_qd3_f8IDROBQIoN9-b______9v9f3_qd3_f8IDROBQIoN9-f______9v9f3_qd3_f8IDROBQIoN9-b______9v9d3_-73_f8IDROBQIoN9-f______9v9d3_-73_f8IDROBQIoNtc-3v_f_-9vNjb-e_3_f8qe0AHgE2gwEihgFjciB1NiB4UjBHJjBCS98-_v___-9vNjb-e_3_f8qe0AHgE2gwEihgFjciB1NiB4UjBHJjBCStc-3v_f_-9vNjb--_3_f8qe0AHSB2NSFnNSF2hyBlNyNlhkB3g2BCh98-_v___-9vNjb--_3_f8qe0AIhNHSiB1hDFnVDVnhjBHF0F2g2BygGGDd9-b______9v9d3_-_3_f8IDROBQIoN9-f______9v9d3_-_3_f8IDROBQIoN"
theorem moreCases16_ok : moreCases16.all Extra.ok = true := by decide +kernel
def moreCases17 : List Extra := records 3 "9-b_____39v9d3_-_zfv8qe0AHgEFOwEIJhA4UxACSyAFFSBWgDBhh9-b_____39v993_-_zfv8qe0ADiB1hkB3g2BCh9-b_____39v9d__-_zfv8qe0ADiB1hkB3g2BCh9-b_____39v99__-_zfv8qe0APQMnRQM2VAFXNQF0NQRodhBFhDFnVUBGOkB3E0BjFEGldEOWdlByh1B4QFGGd9-b___7_39vNjZM-71fv8qe0AIgJHOiB1hjBHJjJFSjJHVlJ4cGCycGKTd9-b_____39vNjZM-71fv8qe0AMQI2QgE1ggETRwEChgFkcyABZyAVYCBTZSB4YiB1RDBCakB3I9-7f39_uv9__-u_qV2fv8YEZCBwEoQ9-b___7_39v9-u_Uu3fv8qe0AFgQoVCC1NCCHZCO1ZkByg9-b___7_39v9-v_Uu3fv8qe0AGgEjVgE4UhAFahBygSBYYjBBh9-b___7_39v9--_Uu3fv8qe0ADjBFJjJFhlByg9-b___7_39v9-__Uu3fv8qe0ADhBygiBVgjBBh9-f---_Nb9-5-u_UuXty8RDZMBxAIJ9-f____Ob9_9d3_-_j208gGZKFQIGOQI4QgEjRwEmQAF4Y9-ff3_7u_9__f3_-_j208IDROBQIoN9-f_3_7u_9__f3_-_j208QDZMBwEIJ9-7f39_uv9-_d3_-7l208aEaBByAYQ9-bf3_7u_9__fkNqVm208IDROBQIoN9-f_3_7u_9__fntqdm208QDZMBwEIJ9-f_3_7u_9__f0f-3n208QDZMBwEIJ9-f____Ob9_9d3_-_n208gGZKFQIGOQI4QgEjRwEmQAF4Y9-f---_Pb9-5___e_z_28iVjIOQInNgETRgE1NgE2QwEiRwEnUyA1RCB2UDBiVDBHKDB4VTBnQUBoJUBGO9-bf3_7_3937fkNqV2_28RDRNBhAYN9-bf3_7_3937-__Uu3_28RDRFPQITdQI1QQI2NgETRgEjRgE3QgE4UQF0JxAGJyAUYyARhyAxRyAXUCBnNSB4N9-f---_Pb9-Jjb-e_3_28iVjABCB1g9-f---_Pb9-Jjb-e_z_38iVjABCB1g9-f---_Pb9-Jjb-e_3_38iVjABCB1g9-ff3_7u_9__899UuXp78IDROBQIoN9-f___7__9v9_u_-_j298IDROBQIoN98-_v___-9vNjZu-73f_8qe0AHiF1hyBlFkB3glByRlFnQ1BmE2BCh9-b_____39vNjb--_z7_8qe0AYQJHNQJ0hQNGhgJ1NwJGOwJGOAKjRAK3QASnViR1hyBlRCC2RDF2VDFnhjBHFjFHhkJYN1BjQHCyEHCyEHGyUHGyUHKFNHKlNtc-3v_f_-9vNjb--_z7_8qe0APgJHOwJoVAK2VyAGWCCjFjBnUjBIVjRYdDGiVkBFelBIJlByRGCCFGC0EGC0c98-_v___-9vNjb--_z7_8qe0APQI2NgE1YgETdgE3gwEyhgFjcyAhVyAXUSB2hiB1NyB4UDB2JDBnhjBHJzBCS9-7__9_uv9_Pjb--327_8QNjOLgQlhBJ3gBJ2hCBTZCB3gCB2hCFjhjJEWkF4UlBCSGClM9-___9_uv9_Pjb--327_8QNjOMQITZQI2QQInNgE1ggETRgE1NwEkUwEChwEHJAFWNQFkJDBGG9-b_____39vNjb--_37_8qe0AEjBHFjFHhlByh2B1gtc-3v_f_-9vNjb--_37_8qe0ATQI2NgE1YgETdgE3gwEyhgFjcxACZxAkcyAUYyABdyAhVyAXUSB2hiB1NyB4UDB2FDBnhjBHJzBCS98-_v___-9vNjb--_37_8qe0AGSF2hyBlhjBHhlByF1BmE2Bygtc-3v_f_-9vNjb-e_z__8qe0AHgE2gwEihgFjciB1NiB4UjBHJjBCS98-_v___-9vNjb-e_z__8qe0AHgE2gwEihgFjciB1NiB4UjBHJjBCS9-b___7_39vNjb--_z__8qe0AMgR4VhJ4RBKnVSB2hDBnJkJ3g0B2E0F2I1Bih2FChGCFFHGlY9-b_____39vNjb--_z__8qe0ALgJHSwFyYwFlgwFTZAK2VkB3UkJFOEGlJlByRFGGJGCFFtc-3v_f_-9vNjb--_z__8qe0ADkB3glByh2BFh98-_v___-9vNjb--_z__8qe0AJhNHSiB1hDFnVDVnhjBHF0F2U0NYZ2BygGGDd9-bf_9_-_9_9933-71__8QDZEHQI1QQIjRQIGOgEYNwECVwEmQAFlN9-ff_9_-_9_9933-71__8QDZEHQI1QQIjRQIGOgEYNwECVwEmQAFlN9-ff___739_9d33-_1__8IDROBQIoNtc-3v_f_-9vNjb-e_3__8qe0AEiB1NiN1hjBHh2Byg98-_v___-9vNjb-e_3__8qe0AHgE2gwEihgFjciB1NiB4UjBHJjBCS"
theorem moreCases17_ok : moreCases17.all Extra.ok = true := by decide +kernel
def moreCases18 : List Extra := records 3 "9-ff___739_9d33-_3__8IDROBQIoN9-b___7_39vNjb--_3__8qe0ADiB1hjBHh2Byg9-b_____39vNjb--_3__8qe0ADiB1hjBHh2Bygtc-3v_f_-9vNjb--_3__8qe0ADiB1hjBHh2Byg98-_v___-9vNjb--_3__8qe0ADiB1hjBHh2BygNHu3_9d_1__dv_5iZ_3d9qOaAIQI4UhAGORB3QRBodRNGdhBlMlByh1BWgNHv3_vd_9_9dOf_iZv6f9aFRGXQI2QQIDSwEkYwESZwEnQwEyVAF2NAF3UAFDWhAoNhAoNxAkUxACZxACZxAkgyABVyAVgDBVgDBWFDBWFTBkJTBxRUBHOZH_9-_3_-V5-499fj_7f9sGxCCgFoQkBoUZH_9-_3_-V5-499fz_7f9sGxCCgFoQkBoUVHv7_-v9_71fWd_id_-f9QOaFEgEjVgE4YhAGOyAlFZD3xgx0c-vX77t_fj_-f9YFZKSQIzZQI4YgE3QgEDSwESRwElhwEoQAJ3UAJDWxAmchB4NyABdyAkFyAVQDBSdDBoUjBCGUBHO9-b___7u__37-u_V___f9aEjBBDBYIVHv7_vp67_evjjh__-7n9sfsABUB3gNHu3_8d_1___PfYf_UNr9zPaIGQI4NwEyZwEoYhAHOyAWcjBocNHu3_9d_1__9PfY9_VNr9qOaIGgEzVgE4UhAHOyAVcSB2NSB4Y9-bf3_7_3_3b_b-__7_29aMjIQwEiVwEnUhAWNhAlhhAzVhA3YxAChxAmgxAyZhB4JhBHOyAVYyAUhSBHGSB4NTBnJ9-bf3_7_3_3rj____7_29aMjIQwEiVwEnUhA1ghAjhhAWNhAzVhA3YxAGhxAyZhB4JhBHOyAVYyAUhSBHGSB4NTBnJ9-bf3_7_3_37_____7_29aMjIPwEiVwEnUhAWNhAlhhAzVhA3YxAGhxAyZhB4JhBHOyAVYyAUhSBHGSB4NTBnJZHvN_-1_9_Xvjjhf_8_29QDZFNQI2UQIzVgEjRgE3QwESZwEyRwEnUwEoQQF2NyAWRyAFSCBnNDB4JZHvN_-1__-3_7f_9_Tl79IDRPBQI4NZHvN__1__-3_7f_9_Tl79jFROFgEjRgE4QAJjVAJ4UUBoNZHvN_-3__-3_6____Tl79iesALQIHOgEzRgE4cwEnQwECehA3QxAyRCB2hyBYQDBXhzBBSdHv_-_9__-_9d__9_7f99jFROFQIjRQI4QAFjVAF4UUBoNZHvN__1__-3_79-9_7_99jFROFgEjRgE4QAJjVAJ4UUBoNZHvN__1__-3_7_-9_7_99jFROFgEjRgE4QAJjVAJ4UUBoNdHv_-_9__-_9d__9_7_99jFROFQIjRQI4QAFjVAF4UUBoNVHv7_vp67_evChj96vS-9sfsABUB3g9-bf__7-___9f8NqV_2-9RDaMEQIGOwEEKhAoNxAGJZDPNn_3f-vX75v83_r_-9QDZFTQIjdgE2cgEjRgE4NwElQwEXJwEXhwEyRwEoQwFCOhA2QhADexAlcxASRxBoJiBHFDB4VTBUcTBBSZD3xgx0c-vX74t8fjv6_9YFZCBwEoUZD3xgx0c-vX76vf_rv6_9YFZCBwEoUVHv7_-v9-71vjjj_3_7_9QGZFOQIjdQI2gQIjRQI3QgE2ggEjVgE2NwEkYwEChwEXJBBjhBB3YhB4RDBGGVHv7_vp67_evjjj___7_9sfsABUB3gdHPvv_-__E7uijjV_v__9sesABUB2gZHPNv_3__u3vijjV_v__9sesABUB2gZF_9a_3v_-_vhjD7_b_O-aEZNCxAYRDFYJZF_9a_3v_-__73f0se_O-aEZNDwESRwEoQDBYJ9-7_39_vvf_f_L27X-rb-ZGRNCQIYZhBYNVHt7_7v_u_vd3_1kq_vb-qGaBNQI3QQIDSgE2UgEzVgE4UhAjVxAkgxAFdBBHOyAYFSB2NSB4YTBSc9-b___7u__779___3e5f-aEjJPgE2cgEXNgE1hgEjVwEidwEHhwEmUwEyVwFoJwFGOyAXUyAYQyABWSBoNTB2J9-b__9____v9d3__99_f-gFaJFQITRQI4QgEFOwEkUAF4U9-b__9____v9d3___9_f-gFaJFQITRQI4QgEFOwEkUAF4U9-b_3_7v__77_v_7X-_f-RDRNBhAYN9-b___7u__3b_b-_3-_f-aEjJQQITZQI1cgEjdgE2gwEChwEmUwEyVQFihQFnYgFHKgF4VyAFFyAUhyAXUSBoNTB2J9-b___7u__7b_b-_3-_f-aEjJQQITZQI1cgEjdgE2gwEChwEmUwEyVQFihQFnYgFHKgF4VyAFFyAUhyAXUSBoNTB2J9-b___7u__3rj___3-_f-aEjJTQITdgE1hwI0VwQldAJ1gwFSZwJGVyAXUyEUhCBjhCB3gCBWhSNHSCC1FCG1RDBWczBhQzBiRUB4J9-b___7u__7rj___3-_f-aEjJUQI2QQIzRgE1ggE2cgEjhgEXNgEjVwEHJwEiRwEmUwEyVAF2gAFzZgF4JgFHSyAFFyAUhyAXUSBoNTB2J9-b___7u__37____3-_f-aEjJPgE2cgEXNgE1hgEjVwEidwEHhwEmUwEyVwFoJwFGOyAFFyAUhyAXUSBoNTB2J"
theorem moreCases18_ok : moreCases18.all Extra.ok = true := by decide +kernel
def moreCases19 : List Extra := records 3 "9-b___7u__77____3-_f-aEjJKwECVANWdyAXgyA1ZyEUZyEFeDBodDJGezJlR0BWN9-b__9____v9d3__b__f-gFaJFQITRQI4QgEFOwEkUAF4U9-b__9____v9d3__f__f-gFaJFQITRQI4QgEFOwEkUAF4U9-b__9____v9d3__7__f-gFaJFQITRQI4QgEFOwEkUAF4U9-b__9____v9d3__9__f-gFaJFQITRQI4QgEFOwEkUAF4U9-b__9____v9d3_____f-gFaJFQITRQI4QgEFOwEkUAF4UVHt7_7v9o2_71f3_3mWt-QDZNCwEYZwIFaVHt7_7v9o2_71f3__mWt-QDZNCwEYZwIFa9-b_3_7v__77_lN7fm21-RDRNBhAYN9-b_39_u__7b_L27X-f7-QDRFYQITRQITRQI2QQI4YgE2cgEjhwEkUwEkUwEHJwEiRwEiRwEmUwEyVAFWNAFWNgF4JhAlNhAldhA2QhBHJyARZyAUFSBTcTB2J9-b_39_v__7b_L27X-f7-QDRFTQIYZwIFaRBiNSBUcSFzhTB2RTFnRTJnRzFWRUBnYlBoMlBCSlNId1BDJFKzZ2FyQ2FoQGCxcGO1RZHvN__1__-3_7d_7_7_7-jFROFgEjRgE4QAJjVAJ4UUBoNZHvN__1__-3_7f_7_7_7-jFROFgEjRgE4QAJjVAJ4UUBoN9-b_39_u__7b_L27X-_7-QDRFYQITRQITRQI2QQI4YgE2cgEjhwEkUwEkUwEHJwEiRwEiRwEmUwEyVAFWNAFWNgF4JhAlNhAldhA2QhBHJyARZyAUFSBTcTB2J9-b_39_v__7b_L27X-_7-QDRFjQI4YwEidQF2NQFnMgFUhgFUhhMWdxIFSxIFSBJ2VRJ0ZRJ0ZhBlchJHVxJkhyAHaSF3giBBOCOlRjB0JDGCVDGCVUFjgUFjgkBYUkBYUkB4ckJDe0FYZlBjQlBCSlNEeFKHZGCBdGCSN9-bf__7-___9f8Nv1n28-RDaMEQI4NgEHOwE0JxAIJZHvN_-3__-3_5____jm9-iesAFDBXJDJXhzBGhkByh2B0gdHv_-____-7tjhjfz_d_-sesABUB2g9-bf3_7_3_37d3___b5_-aMjACDBXgDByhVHv7_vp67_6vhjj7_f5_-sfsABUB3gdHv_-___4677-_f7-3_O_IDRPBQI4N9-f_3_7_f_7bebuV__eX_ZWrACxAmgyARhZH79_33_e7_-6_u73_fX_QGZFSQI2UQIzVgEjVgE3QgEDSgE4YwEmQwECaxAYJxAiRxAYZRB2NyAUgyAFFyAFdCBHOTBhcjBEG9-7f39_uv9__89Bfu7rb_YEZCBwEoQ98ueN___uf998V1L__rb_jHZCCwEoQDBoc98ueN3__uf9_8V1L__rb_ZEjCCwECSxAoQ98ueN___uf9_8V1L__rb_jHZCCwEoQDBoc9-7_39_uvf__9_3-79vb_ZEZCBxAoQ9-7__9_uvf__9_3-79vb_ZEZCBxAoQ9-b___7_39v9--7Vf_3d_qe0IUQITdQI1QQIjRQI2NwEmQwEmQwECSQF0JgFCdhA3UxAiVxAIZhBYJhBFOCB1YSB2FiBVgiBXRDBBakBzJ9-b___7_39v9-v7V9_3d_qe0IWQITRQIjRQI2NQI3QgE1QgEjVgEjVgE4UwEkUAFXNgFCdhA2QhAFaxAyRhBIJhBEOCB1YSBYYiBXRDBnFjBBhkBzJVHv7_-v9-71-U99f907f_QGZFFQIHOgEjVgE2NgE4YwEXJVHv7_-v9_71-U99f907f_QGZFUQIjRQI2UQI3QQIzVQIHOgEjVgE2NgE4YwEkUwECdAF3UAFDWxAkYxASZxAHVBBoNRB2NDBVgDBxVUBHOVHv7_-v9-71_U99f907f_QGZFFQIHOgEjVgE2NgE4YwEXJ98ueN3_d-brPjb-mP17f_1XsACSBGhlBng98ueN3_d-br_8V9L-37f_1XsIPQQldgE1QgU2hwIHhAFWJgJYdwFlhAK2NyAxVCBWdCV4ZSBXMEC3YGCjQHCFZ98ueN3_f-b__8V9L-37f_1XsIQQITdQI1gQI2QQI4NQIDSgETZgE1cgEnNAF1YAFThAFGOQFyZQFocUBmcUBHK1BIZZHvN-v3_-_v-499fj_7f_YFZCBwEoUZF_97_3v__3eaW93_f-f_wHRDCQI4YgF4c9-b__9____v993_-79-f_gFaBJgE2gANlhQFkNgFkggFFJgJINgJ1NiBHOjB4J9-b__9____v99__-79-f_gFaBDgE2gAFlhgFkgZF_97_3v__3eaW9z__-f_wHRDCQI4YgF4cZF_97_3v__3eaW93__-f_wHRDCQI4YgF4cVHv7_-v9-71-W9-_tf_f_QGZNEwEYZQFoJgFFOAGWJVHv7_-v9-71_W9-_tf_f_QGZNDwEYZgJFegNYdVHv7_-v9-71-W9__tf_f_QGZNEwEYZlBygGCnUGCzVVHv7_-v9-71_W9__tf_f_QGZNGQIjVwElYwEYZQFoJgFCOAGWJ9-b__9____v9d__-7t_f_gFaBHQIjRQIGOQI4QwEEKwEmQAFlNAF4U"
theorem moreCases19_ok : moreCases19.all Extra.ok = true := by decide +kernel
def moreCases20 : List Extra := records 3 "9-b__9____v99__-7t_f_gFaBDgE2gAFlhgFkgVHv7_vv973f_W9-_92_f_RDRGTQI2gQIjRQIjRQI4NQI4QgE2UgEDawECVwEkYhA2QhAjVhAnNxA0JxAYJxAFSBBoNhBIJiBFGDBWFNHv3_vd_9_99tc_9f3_f_aFRGIQI4NgEjVgE3UwEYJxA1JyARdyAYUSBnNNHv3_vd_9_99tc__f3_f_aFRGIQI4NgEjVgE3UwEYJxA1JyARdyAYUSBnNVHv7_vv9_71_W9-7v3_f_QOjNHQMUdgJFeBB3gRBzR0FYJ0JYZ2BFSVHv7_vv9_71_W9_7v3_f_QOjNMQI3QQIDSgEjVgE2NgE4YwEkUwECdAF3UAFDWDBVgDBxVUBHO9-b__9____vNjb--_3_f_gFaBCwEkgAF1g9-b__9____v993_-79_f_gFaBDgE2gQFkhgFlg9-b__9____v9d__-79_f_gFaBFgE2gANlhQFkNgFlggNUh9-b__9____v99__-79_f_gFaBDgE2gAFlhgFkgVHv7_vv973f_W9-_9-_f_RDRGZQI2cQI2gQIjRQIjRQIjVQI4QgE2UgE4UgEDawECVwEkYgFXJhA2QhAjVxA0JxAFSBBoNhBIJyARhyAXFyA1ZSBoNiBFGiBXMDBWFNHv3_vd_9_99tc_9f__f_aFRGTQQnVgEoNwEYZgF0VwFGVAG1IxQlhRB3gRBjRRBjRRBGehJ1QjBoEUB4NUFjdlB0IlFnQFCGNFCiNNHv3_vd_9_99tc__f__f_aFRGhQI2QQIjVQIjVQIDSQI4UQI4UwEkYwESZwEYJwEYRwEnQwEyVAF2NAF3UAFDWxAkUxAkUxACZxACZxAlYxAlYxACWxACWRBoNRBoNyABVyAYUDBWFDBWFDBYUTBkJTBxRUBHOVHv7_-v9-71-W9-_t__f_QGZNGQIjVwElYwEYZQFoJgFCOAGWJVHv7_-v9-71_W9-_t__f_QGZNGQMYZQFoRQJ2QQJDSAGWdAKldVHv7_-v9-71-W9__t__f_QGZNGQMYZQFoRQJ2QQJDSAGWdAKldVHv7_-v9-71_W9__t__f_QGZNGQIjVwElYwEYZQFoJgFCOAGWJZHvN__3_4-3LDihm02jn_sWjACDBlgUB2gdHPvv___4mf7899V_z7n_RGRDBhA4YdHPvv___4mfb9--m_r9r_RGRDBhA4Y9-b__9____vNjZM-71fv_gFaBCwEkgAF1g9-7_39_vvf__-u_7f2fv_ZGRFIQITRQI3QQI4NxAkUxAiVxA2RxAIZBBXN9-f---_t__8-fv_e_7fv_pG0KHQI1gQIoNQIDSgE2QwEiRAFDaRBoY9-b___7_39v9-u_V__fv_qe0AsQITdQI3QgETRgEzRgEzRgE4QgE4QgE4UwEkUwEnUwEnUwECSwECWwECWAFXNQF0JhAFOhAFOhAFOhA3UxAIJxAIJxAIJxAyRyABhyABhyAVgyAVgyAUFyAUFyAUFyAUFyAXQyAXQyAxVyAxVCB4NCB4NSB2FSBYYDBnFDBBaTBHKTBHK9-b___7_39v9-v_V__fv_qe0AfQI2QgETRgEzRgE4QgE4UwECVwEidwEmUgFkchAFOhAFOhA3UyABZyABhyAVYyARhyAUFyAXQCBTZCB4NSB2FSBnNSBYYiB1RDBSZTB4JTBHajBBhjBVgjB0VkB3I9-b___7_39v9--_V__fv_qe0AlQITdQIjRQI2NQI3QgE2cgE1QgEjRgEjVwEkUwEmQwEnUwECSwECWAFXNQF0JgFCdxAIJxAIJxAyRyAUYyAUgyARZyAVgyAxRCB1YCB1YCBHOCB4ZSB2NiBBhiBVgiBXRiBXRDBnFDBBaTBHKkBzJ9-b___7_39v9-__V__fv_qe0AXQI2QgE2cgEjRwECVwEidwEmUgFkcyAUgyARhyAFFyAxRyAXUCBHOCB4ZiBBhiBVgDBSZTB4JTBHajBBhjBVgjB0VkB3IZHvN__3_4-3LDijm03nv_sWjACDBlgUB2gZHrN-m1_f3PPDijm03nv_iXjABCB3g9-7f7__e_9-_9_73bvvv_QFjBZQIThQI1QQI1QQI2NQIDSgETRgEWNgElhgElhgE2QgE2QgEHOwECVwE0JwEoJAFFOQFEKhAjRhAjRhA4YhA4YxAGJxAGJiBEGiBEG9-_f7__e_9-_9_73bvvv_IDRGKQIThQI1QgETRgElhgE2QQFEKhAjRhA4YxAGJiBEG9-7f7__e_9__9_73bvvv_QFjBZQIThQI1QQI1QQI2NQIDSgETRgEWNgElhgElhgE2QgE2QgEHOwECVwE0JwEoJAFFOQFEKhAjRhAjRhA4YhA4YxAGJxAGJiBEGiBEG9-_f7__e_9__9_73bvvv_IDRGKQIThQI1QgETRgElhgE2QQFEKhAjRhA4YxAGJiBEG9-7f7__e_9-_9_737vvv_QFjBfQIThQI1QQI1QQInNQI2hQI2hQI3QQI3QQIDSgETRgEWNgElhgElhgEHOwECVwEHJwEoJAFFOQFEKgF4IgF4IhAzRhAzRhA4chA4cxAGJxAGJxBEKxBEKyAnFyAnF9-_f7__e_9-_9_737vvv_IDRGPQIThQI1QQInNQI2hQI3QgETRgElhwEHJQFEKgF4IhAzRhA4cxAGJxBEKyAnF9-7f7__e_9__9_737vvv_QFjBjQI1gQInNQIzRQIzRQI4QgE1QgEWNgE2QgE2QgE4NgEDSgEDSwECVwEHJwEoJAFFOQFIJhAXZhAXZxAkdxAkdxACSxACSBB4NBB4NhBjchBjcyAFZyAFZyAYQyAYQCBGOCBGOSBxYSBxY9-_f7__e_9__9_737vvv_IDRGKQIThQI1QgETRgElhgE2QQFEKhAjRhA4YxAGJiBEG9-7f7__e_9-_9_73bv_v_QFjBZQIThQI1QQI1QQI2NQIDSgETRgEWNgElhgElhgE2QgE2QgEHOwECVwE0JwEoJAFFOQFEKhAjRhAjRhA4YhA4YxAGJxAGJiBEGiBEG9-_f7__e_9-_9_73bv_v_IDRGKQIThQI1QgETRgElhgE2QQFEKhAjRhA4YxAGJiBEG9-7f7__e_9__9_73bv_v_QFjBZQIThQI1QQI1QQI2NQIDSgETRgEWNgElhgElhgE2QgE2QgEHOwECVwE0JwEoJAFFOQFEKhAjRhAjRhA4YhA4YxAGJxAGJiBEGiBEG9-_f7__e_9__9_73bv_v_IDRGKQIThQI1QgETRgElhgE2QQFEKhAjRhA4YxAGJiBEG9-7f7__e_9-_9_737v_v_QFjBZQIThQI1QQI1QQI2NQIDSgETRgEWNgElhgElhgE2QgE2QgEHOwECVwE0JwEoJAFFOQFEKhAjRhAjRhA4YhA4YxAGJxAGJiBEGiBEG9-_f7__e_9-_9_737v_v_IDRGKQIThQI1QgETRgElhgE2QQFEKhAjRhA4YxAGJiBEG9-7f7__e_9__9_737v_v_QFjBZQIThQI1QQI1QQI2NQIDSgETRgEWNgElhgElhgE2QgE2QgEHOwECVwE0JwEoJAFFOQFEKhAjRhAjRhA4YhA4YxAGJxAGJiBEGiBEG9-_f7__e_9__9_737v_v_IDRGKQIThQI1QgETRgElhgE2QQFEKhAjRhA4YxAGJiBEG9-b_3_7v__77fkN7Xu_0_RDRNBhAYN9-b_39_u__7b9S6vur91_QDRNBgEYN9-ff___Ob9_ti3fVfv91_gGZCEQI2QgEjRwEoQAF2g"
theorem moreCases20_ok : moreCases20.all Extra.ok = true := by decide +kernel
def moreCases21 : List Extra := records 3 "9-b_39_u__77_33-3v91_QDRNBgEYN9-b_39_u__77_3_-3v91_QDRNBgEYN9-f---_t__8-fnte_s_1_pG0KHQI1gQIoNQIDSgE2QwEiRAFDaRBoYVHv7_-v9-71-W8f7n_t2_QGZNDwEYZgJFegNYdVHv7_-v9-71_W8f7n_t2_QGZNDwEYZgJFegNYd9-bf_9_-_3_7d_3-__22_QDZMBwEIJ9-bf_9_-_3_7d__-__22_QDZMBwEIJZHvN__1_9_X_7d_7_zn3_oGZKIQI2UQIzVQIHOQI4UgEjVwEnUQF2NQF4YZHvN_-1__-3_5f_9_zn3_IDRPBQI4NZHvN__1__-3_5f_9_zn3_jFROEgEoRCBoVUBGKUBoNZHvN__1_9_X_7d___zn3_oGZKIQI2UQIzVQIHOQI4UgEjVwEnUQF2NQF4YZHvN__1__-X_5f___zn3_oWjBIQIzVQIHOQI4UwEFKwEnUQF2NQF4YyABSZHPNv_3__u3ODihm02n3_sesABUB2gZHPNv_3__u3PDihm02n3_sesABUB2gZHvN__3__-3PDihm02n3_sWjACDBlgUB2gZHvN__1_9_X_5_f9f3n3_oGZCCQI2ggFoUZHvN__1_9_X_5__9f3n3_oGZCCQI2ggFoUVHt7_6v9t2__W93_dz_3_ROjAJQI2gQI4NQIDShA2QhAnNxACZxA0JBBGOhBIJVHv7_-v9-71-W9-7_z_3_QGZFFQIHOgEjVgE2NgE4YwEXJVHv7_-v9-71_W9-7_z_3_QGZFFQIHOgEjVgE2NgE4YwEXJdHv__-_9-7_--_-7_z_3_pGRDCQI4URB4YVHv7_-v9-71-W9_7_z_3_QGZFFQIHOgEjVgE2NgE4YwEXJVHv7_-v9-71_W9_7_z_3_QGZFFQIHOgEjVgE2NgE4YwEXJdHt__699t2__d_3_r3_3_hOjIQQIjRQI4QgEjRgE3UgEDWwEkYwEIJAF4YhA2QhA2NxACSyARdyAlFyAYUSBHOkBoEVHv7_vp67_avChi9avS6_sfsABUB3gVHv7_vp67_6vChi9avS6_sfsABUB3gZF_9a_3v_2_faW93_7e7_RDRGJgFShgFoQxAlJRB2IBCiNiBYUjBBhkBjgGCUJNHv3_-d__2TfOf_m_r67_RDRGSQIjRQI2UQIzVQI4QwEyRwEnUAFjVAF4UQF2NhAnNxACVxAkcxAChyAUUDBRhDB1FTBmQUBoNVHv7_-v__-bvjji_X_77_sesABUB2gVHv7_-v__-bvjji_X__7_sesABUB2gdH__e____8_9__9z_7d9_IDRGjQI2UQInNQInNQIzVQI4UgE2UgEzRgE4QwEoJQF4ZgFlcgFDKgFDWhAjVhAjVhAGOxAWdxAWdxAlhxAlhxAHWxAHWhBychBychBoMhBoMyAkdyAGhyAYFCB4NiB1FiB1FiBXNiBBOTBWIdH__e____8_9__93_7d9_IDRGUQIjRQInNQI4QgE2UgEzVAFjVAF4UxAlJxAWRxAHWyAGFyAkVSB2NDBiFDBmUTBoETB0FTBHJTBCSUBoN9-7f7__e_9-_-_37-9d9_QFjBmQIGSgE4RQFnMwJ0YwNoRAGGVAGGVAOkVBB2gRByZRByZhB1chBDehJHhxBSZBCUNyAnRCB4VSB3YSB3YSBDaSF0ciBTUiF0gTFCdjFCSzBFSUFjYUJoN0BoMlBYI1BhQ1BhQ1FkJ1FkJFCBNGCTQGGDJ9-_f7__e_9-_-_37-9d9_IDRGRQI1cQIThgElNgEWdgE4UgEDawE0JQFHKhAjRhAoNxAGJyAUgyA2RCBHOCB4ZiB3QiBBS9-7f7__e_9__-_37-9d9_QFjBhQI1YQI1cQI1gQITRQITRQIjRQI2NQIzRQI4QgE1QgE3QgE3QgE4UgEDegEDewECVwE0JwE0JwECSAFoVAFzVQFmQQFHShA1QhA1QhAXhhAXhhAzRhAzRRBIJRBIJyBEGyBEG9-_f7__e_9__-_37-9d9_IDRGLQIThQI1QQInNgEzRgE4cwEHJhATRhA1hhA3QRBEKyBIF9-7f7__e_9-_-_37_9d9_QFjBHgElNgE4UwEHJwECShAGOxA4JyAnF9-_f7__e_9-_-_37_9d9_IDRGPQIThQITRQInhQI4QgElNgE4UgEDeQFHKwFYJhA1NxAkUxAGhBBYNhBCOyAnF9-7f7__e_9__-_37_9d9_QFjBPQITdQI1gQI2NgE1QgE3QgEDSwECSQF4JhATRhAoNxAGJyAUgCB1cCBHOSBxR9-_f7__e_9__-_37_9d9_IDRGLQIThQI1QQInNgEzRgE4cwEHJhATRhA1hhA3QRBEKyBIFZH_9u_3__6_eb-97_7f9_QDRGPQIDWgE2UgEnVgMUdwElJAGSNhAoNxA2RxBjQCB3ECF4UCGDZTBCSjFkgEKlNdHv_-_9__-_9d__9_7f9_jFROFQIjRQI4QAFjVAF4UUBoNZH_9u_3__6_eb-9__7f9_QDRGLgEjRgE4QwESRwElJwEmQAJjVAJ4UyAFSDBShDBmUUBoNdHv_-_9__-_9d__9_7v9_jFROFQIjRQI4QAFjVAF4UUBoNdHv_-_9__-_9d__9_7_9_jFROFQIjRQI4QAFjVAF4UUBoNVHv7_vp67_6vChj96vS-_sfsABUB3g98ueN__Y2ar_8V9L_zb-_hNjIOQITRQI2QgEnNwECZwE0JwEoQAFTZAF1ghA1NxAkUxAHJxACSBB2UUBoF98ueN_5rqX8_fcbv12b-_RDaMCwEEKxAIJ"
theorem moreCases21_ok : moreCases21.all Extra.ok = true := by decide +kernel
def moreCases22 : List Extra := records 3 "9-f---_t__8-fsfez_t-_pG0KHQI1gQIoNQIDSgE2QwEiRAFDaRBoY9-f_3v_-7ff_f0f-3Z2-_QDZMBwEIJ9-bf_9_-_9_tBv77ub2-_QDZMBwEIJ9-bf_9_-_9_9f3__bf2-_QDZMBwEIJ9-bf_9_-_9_9f3__ff2-_QDZMBwEIJ9-f_3v_-7ff_f0f-352-_QDZMBwEIJ9-7f7__e_9-_-_37-9d__QFjBrQI1QQI2QQI2QQI2QQInNQInNQInNQIDSQIDSQIDSgEWNgEldgEldgEjRgEzRgEzRgE4QgE4QgE4UgE4YwEHZwEHZwEoQAFGOAFGOgFycgFycgFEKhA1NhAGOxACVxAkhxAHKBBFOhBoMyABhyABhyAUdyAUdCB4NCB4NSBXMSBXM9-_f7__e_9-_-_37-9d__IDRGWQIThQI1QQI2QQInNQIDSgEWNgEldwE0JwEHZwEoQAFGOgFychATRhA1NhAoNhAoVxAGJxAHKRBEKyA2VSBxYSBXM9-7f7__e_9__-_37-9d__QFjBrQI1QQI2QQI2QQI2QQInNQInNQInNQIDSQIDSQIDSgEWNgEldgEldgEjRgEzRgEzRgE4QgE4QgE4UgE4YwEHZwEHZwEoQAFGOAFGOgFycgFycgFEKhA1NhAGOxACVxAkhxAHKBBFOhBoMyABhyABhyAUdyAUdCB4NCB4NSBXMSBXM9-_f7__e_9__-_37-9d__IDRGLQIThQI1QQInNgEzRgE4cwEHJhATRhA1hhA3QRBEKyBIF9-7f7__e_9-_-_37_9d__QFjBVgElhgMGhAGyQxAGJxA4RBBjJhB0gBKTZBKFZyE2VyQnViBBSCCWQDBWcDBidjBnQzBRRzBFSzBoRzFChDGkc9-_f7__e_9-_-_37_9d__IDRGXQIThQI1QQInNgEWNgEldgE4YwEHJhATRhA1NhA2QhAGOhAoVRBEKyABhyAnFyAnRyA2VCB4NCBHaSBxYSBXMiBzRiBYQ9-7f7__e_9__-_37_9d__QFjBcQI1gQI1gQITRQITRQI2NgE3QgE3QgE4UgEDegEDewE0JwE0JwECShA1QhA1QhA1NhAXhhAXhhAoNhAzRhAzRxAGJxAHKRBIJRBIJyAUFyBEGyBEG9-_f7__e_9__-_37_9d__IDRGLQIThQI1QQInNgEzRgE4cwEHJhATRhA1hhA3QRBEKyBIFdHt_-799t2f_9f3_-2f__hOjINQIjVQI3UwElYwEYJwEyVQFnNhA2NxAHJxACSyAkFyAYQCB2gkBhgdHu_-99_1_79dfb9f3f__wHRLFQI2gQI4NgE3YwEyZgFocdHu_-99_1_79dfb9_3f__wHRLFQI2gQI4NgE3YwEyZgFocZHPNv_3__u3PDijm03j__sesABUB2gZHvN_-3__-3PDijm03j__iesACCB2gDBShZHvN__3__-3PDijm03j__sWjACDBlgUB2gZHvN-v1_93P_5_f93xn__ZFrKLQIjVQI3UwElYwESRwEyVQFnNhA2NxAlQxAXJyAkFTBIFZHvN__1_9_X_7d_7_zn__oGZKHQM4VwEngQF2NQFoJQJ4YyAFezBYJZHvN_-1__-3_5f_9_zn__IDRPBQI4NZHvN__1__-3_5f_9_zn__jFROEhAoRCFoVkJYNEKlNZHvN__1_9_X_7d___zn__oGZKIQI2UQIzVQIHOQI4UgEjVwEnUQF2NQF4YZHvN__1_9_X_5_f9f3n__oGZCCQI2ggFoUZHvN__1_9_X_5__9f3n__oGZCCQI2ggFoUZHPNv_3__u3PDijm03n__sesABUB2gZHvN_-3__-3PDijm03n__iesACCB2gDBShZHvN__3__-3PDijm03n__sWjACDBlgUB2g98ueN3_d-brf_b-mP9z__1XsACSBGhlBngdHv__-_9-7_e_9_m_b3__pGRLJQI2cgEnNwE1JhA2UhA4ZxASZhBlghBXJyAlFdHv__-_9-7_e__fm7f3__pGRLJQI2cgEnNwE1JhA2UhA4ZxASZhBlghBXJyAlFVHv7_vp67_evhjj7_f5__sfsABUB3gZD3xgx0c-vX74t8fjv6__YFZCBwEoU98ueN___uf998V9L_z7__jHZCCwEoQDBoc98ueN___uf9_8V9L_z7__jHZCCwEoQDBoc98ueN3_d-brPjb-mP17__1XsACSBGhlBng98ueN___uf998V9L_37__jHZCCwEoQDBoc98ueN3__uf9_8V9L_37__ZEjCCwECSxAoQ98ueN___uf9_8V9L_37__jHZCCwEoQDBoc9-b__9____vNjb--_37__gFaBCwEkgAF1g98ueN___uf998V9L_77__jHZCCwEoQDBoc98ueN___uf9_8V9L_77__jHZCCwEoQDBoc98ueN___uf998V9L__7__jHZCCwEoQDBoc98ueN3__uf9_8V9L__7__ZEjCCwECSxAoQ98ueN___uf9_8V9L__7__jHZCCwEoQDBocVD3Rhxuf_-bfWN_3t18__zX7ABzBmg"
theorem moreCases22_ok : moreCases22.all Extra.ok = true := by decide +kernel
def moreCases23 : List Extra := records 3 "VD3Rhxuf_-bf1u8vl38__zX7ABzBmgZHPNv_3__u_uijjV_v9__sesABUB2gZF_97_3v__3eaW93_b-__wHRDCQI4YgF4cZF_97_3v__3eaW93_f-__wHRDCQI4YgF4c9-f_3_7_f_7beb-V_7-__ZWrACxAmgyARhZF_97_3v__3eaW9z_7-__wHRDCQI4YgF4cZF_97_3v__3eaW93_7-__wHRDCQI4YgF4c9-f_3_7_f_7beb-V__-__ZWrACxAmgyARhZF_97_3v__3eaW9z__-__wHRDCQI4YgF4cZF_97_3v__3eaW93__-__wHRDCQI4YgF4cZHPNv_3__u_uijjV_v___sesABUB2gdHt_-799t2f_9f3_-2___hOjINQIjVQI3UwElYwEYJwEyVQFnNhA2NxAHJxACSyAkFyAYQCB2gkBhgdHu_-99_1_79dfb9f3___wHRLFQI2gQI4NgE3YwEyZgFocdHt__699t2__d_3_r3___hOjIUQIjhQIjRQI2UQIHOQIHOQI4QgEjVwEkYAF4YgFFKhA2NhA2NhA4YxAUJxAHJxAHJxACSyAlFiBEGkBoEdHu_-99_1_79dfb9_3___wHRLFQI2gQI4NgE3YwEyZgFoc9-b__9____vNjb--_3___gFaBCwEkgAF1g"
theorem moreCases23_ok : moreCases23.all Extra.ok = true := by decide +kernel
def moreCases : List Extra := [moreCases0, moreCases1, moreCases2, moreCases3, moreCases4, moreCases5, moreCases6, moreCases7, moreCases8, moreCases9, moreCases10, moreCases11, moreCases12, moreCases13, moreCases14, moreCases15, moreCases16, moreCases17, moreCases18, moreCases19, moreCases20, moreCases21, moreCases22, moreCases23].flatten
theorem moreCases_ok : moreCases.all Extra.ok = true := by
  simp only [moreCases, List.flatten_cons, List.flatten_nil, List.all_append, moreCases0_ok, moreCases1_ok, moreCases2_ok, moreCases3_ok, moreCases4_ok, moreCases5_ok, moreCases6_ok, moreCases7_ok, moreCases8_ok, moreCases9_ok, moreCases10_ok, moreCases11_ok, moreCases12_ok, moreCases13_ok, moreCases14_ok, moreCases15_ok, moreCases16_ok, moreCases17_ok, moreCases18_ok, moreCases19_ok, moreCases20_ok, moreCases21_ok, moreCases22_ok, moreCases23_ok, List.all_nil, Bool.and_self]
theorem moreCases_sound (z : Extra) (hz : z ∈ moreCases) : z.claim :=
  Extra.sound z (List.all_eq_true.mp moreCases_ok z hz)
end Ququart.Algebra

/- ImpossibleData -/
namespace Ququart.Algebra
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
def badCases0 : List Impossible := records 2 "9-f---_Pb9-pj_9fP44mTIQI1YQIThQI2NgE1ggEXNgEjVwE4JQFGK9-f---_Pb9-pj_9fP44mTIQI1YQIThQI2NgE1ggEXNgEjVwE4JQFGKdHPvv___4mf79f_3Pg2tWIQI2UQI4NQIDWhAnNxASZxA1JxAoURBGOdHPvv___4mf79f_3Pg2tWIQI2UQI4NQIDWhAnNxASZxA1JxAoURBGO9-f___7-f_77d_3-7dwuXfQIoNgE1QgE2QgE2QgEDSgEDSwECVwE0JwEIJwEIJwEiVwEnUAFzVhATRhA4YxAkUxACSBBYNBBnVBBFahBkgyABZyABZyAVYyAxVyAYQyAYQCBGOCBGOTBnJUByF9-f___7-f_77d3_-7dwuXVQI2QQIGOQIodgETRgEYNgEFewEHJwEHJwEEKwEmUwEyVwF4IhA1QhAjRhAzVhA3YhB0JyARZyAXUSBHFTB2J9-f___7-f_77d33_7dwuXhQITRQITRQIjRQI3QQI4QQI4QgEFOgEzRwE0JwEIJwEIJwEmQwEiVwEnUAF3YhA2QhADWxAkUxAkUxACSxACSBBYNBBYNyABZyAVYyAxVyAYQCBGOCBoVCB1ZSBBhTBnJkBXI9-f___7-f_77d_3_7dwuXVwEkUwEyVwEHZwIYZwNWhhMlhxAGVBNYdCCXUCCxZDBVcDBhhDBhhDF4JTBiFjBUIDCmQkJzh0FSN0FoYHCWJ9-f___7u_9_7d_3_7dwuXSQI1QQI2NQIDSgEXNgEjRgE4QwEEKwEmUwEyVxACVxAoQBBFOyAUYyARZyAXUyABSCBoNTB2J9-f___7u_937d_v_9dwuXTQI2QQI2NQInhgETRgEXNgE1hwEHJwEmUwEyVwF4IhA1QhAjRhADWhA4YhBEKyARZyAXUSBIFTB2J9-f___7u_9_7d_v_9dwuXTQI2QQI2NQInhgETRgEXNgE1hwEHJwEmUwEyVwF4IhA1QhAjRhADWhA4YhBEKyARZyAXUSBIFTB2J9-f___7-f_77d33-_dwuXVQI2QQIGOQIodgETRgEYNgEFewEHJwEHJwEEKwEmUwEyVwF4IhA1QhAjRhAzVhA3YhB0JyARZyAXUSBHFTB2J9-f___7-f_77d3_-_dwuXVQI2QQIGOQIodgETRgEYNgEFewEHJwEHJwEEKwEmUwEyVwF4IhA1QhAjRhAzVhA3YhB0JyARZyAXUSBHFTB2JdHt_-7_9o2_7d_3_NwfvXIQI2QQI4NQIDShAnNxACZxA0JxAoQBBGOdHv_-___4677d___PwfvXMQIjdQI2QQI4NgE3QgEDSwEIJhAjRhB0JyAGdyAYQCBHOiBxcdHv_-___4677--__PY3vXMQI2QgEnNgEzRgE4cwFEKhAHOxACZxAIJxAEeBB2NxBoMyAkF9-b_39_v__37_u77Ow_vXSQITRQI2QQI4NgEjRgE3QwEkUwEiRwEmUwEyVAFWNhAFOxAIJyAUYyARZyAUFyAFdCBnNTB2JVHv7_vv9_z09W9__9-_BbYQIjdQI2QQI3UQIDWgEnNgEzVgE4cwEkUwECZwFFKhAjRhAjVhA2NhA2hhA3UxAkYxAHJBB2URBHahBEKhByVhBIVxBYJDBlFVHv7__v9-z09W9__Pw_3bIQI2UQI4NQIDWgEnNwESZwE1JwEoUQFGOZHvN_-3_-7_-7_f_b_77dWgQ4VAJ2UAJoVAJHWBOWRBO1RCNGWSBoRiBDdiB1ciBEWiN4VCCGNDBCaDBYZzBCWzBoYUNnhkJ1h1BkMGG0cHGDVdHLvv3-7bE7-9fv3Lo_7dKQI2UQIDWgE4NwEFKhAnNxASZxAoURBGOyAFFyA0FVHv7_vv9_71_W9__9__BfNQI2QQIDSgEnNgEzVgE4cwEkUwECZwFFKxA0hxAHVBBGOxBYNDBlF98ueN__7uf9_fMbt13b-fKAGiRAK0ZBClcBCWdBK2VECnVFG2RGCUcGCxJHCCZ98ueN3__uf9__P_t_3_-fMwRFahBkUhByVhBIVxBGhBCjJDCXUDGSZ0BRh2BFGGGlMHC0URHuJ_8n-261_Q95fOwj_fIQI2UQI4NQIDWgEnNwESZwE1JwEoUQFGORHuJ_8n-261_Q95fOwj_fIQI2UQI4NQIDWgEnNwESZwE1JwEoUQFGOZHvN_-3__-3_499fPwj_fNQI2UQI4NQIDWgEjRgE3QwESZwElQwEyRwEoUQFGOyAWRCBnNDB1JZHvN_-3__-3_499fPwj_fNQI2UQI4NQIDWgEjRgE3QwESZwElQwEyRwEoUQFGOyAWRCBnNDB1JJHNFv7X9tmz_pc33Nwn_fIQI2UQI4NQIDWhAnNxASZxA1JxAoURBGOJHtF_7V9t2z_p83_Nwn_fIQI2UQI4NQIDWhAnNxASZxA1JxAoURBGORHuJ_9n-261_S97_Own_fIQI2UQI4NQIDWgEnNwESZwE1JwEoUQFGOZHvN__1__-3_79__Pwn_fQQI2gQIjVQI4NgEjRgE2UgE3QgEDWwElQwEyRgFYJyAIVyAEaCBnNSBGOiBYNDB1J9-_f7__e__-f_Z-7-vv_fOQI1YQITdgE4NgEHWwEHJQFmcQFihhAGOhAoVxAkJRBmgRByZyAIFlBHG9-_f7__e___f_Z-7-vv_fOQI1YQITdgE4NgEHWwEHJQFmcQFihhAGOhAoVxAkJRBmgRByZyAIFlBHG9-_f7__e__-f_Z-_-vv_fPgETRwEkgAF3gQFmgQFyhQFiRhA1QxAChBBjhRBnQyAEGkBRh0BYUlB4R1BGS9-_f7__e___f_Z-_-vv_fPgETRwEkgAF3gQFmgQFyhQFiRhA1QxAChBBjhRBnQyAEGkBRh0BYUlB4R1BGS9-_f7__e__-f_Z-7-_v_fPgETRwEkgAF3gQFmgQFyhQFiRhA1QxAChBBjhRBnQyAEGkBRh0BYUlB4R1BGS9-_f7__e___f_Z-7-_v_fPgETRwEkgAF3gQFmgQFyhQFiRhA1QxAChBBjhRBnQyAEGkBRh0BYUlB4R1BGS9-_f7__e__-f_Z-_-_v_fPgETRwEkgAF3gQFmgQFyhQFiRhA1QxAChBBjhRBnQyAEGkBRh0BYUlB4R1BGS9-_f7__e___f_Z-_-_v_fPgETRwEkgAF3gQFmgQFyhQFiRhA1QxAChBBjhRBnQyAEGkBRh0BYUlB4R1BGSVHt7_6v9t2__U91fNw7_fIQI2QQI4NQIDShAnNxACZxA0JxAoQBBGO9-_f39_uv9-f_bu9_f__fKQITZQI1cQInNgEGWQFihQFnYhA4VRBidRBmglBHG9-_f39_uv9_f_bu9_f__fKQITZQI1cQInNgEGWQFihQFnYhA4VRBidRBmglBHGZHrN-m1_f3v_7_u_n3HWnNQIjVQI4UgE3QgEDSwElYQFoNhA2NyABdyAFFyAUhyAkFCBHOTBYIZHrN-m3_e3v_7_u933HWnLQI4NgE3QgEDShA2hxAYdxBygyAFdyAkhCBHOiBTgTBhcZHvN-v1_93P_5__9X3HenIQI2UQI4NQIDWhAnNxASZxA1JxAoURBGOVHNKOqu_rNuphDjDnd_8nIwEkcwEChwEFKxACdxAUJxAoQyA1FDBHGZHvN__1__-X_5_f_b3HOrTQI2UQIzVQIzVQI4UgEjVgE3YwESZwElQwEyRwEnUQF2NhADeRBodxBShyAUcCB2UiBHVDB1JlBhc"
theorem badCases0_ok : badCases0.all Impossible.ok = true := by decide +kernel
def badCases1 : List Impossible := records 2 "9-b_39_v__37-u_Rb2f_rSQITRQI2QQI4NgEjRgE3QwEkUwEiRwEmUwEyVAFWNhAFOxAIJyAUYyARZyAUFyAFdCBnNTB2JdHv_-___4677-_f_9-HOtLgE2UgEnNgEzRgE4QgEDWyABhyAVgyAXRyAkVCB4NSBGOdHLvv3-7bE7-d_v3wqv_tJQI2QQIDSgE4NwEEKhAnNxACZxAoQBBGOyA0F9-b__7_-_f_9d3_-_9GevTwI4ZwFDahNIdCBHOSNGSyBIVyNEWCCxUCCUUTBoJTBGeTJoRzBSgDKHVkFzVlJ0cGCDFGC0FHChM9-bf_9_-_9_9d3__f_GevfQIThQI1QQI1QQIjRQIjRQI2hgE2UgE3QgEDSgEYdwECVwECVwE0JwEIJwEmQwEmQAFlNAFlNwFDKhA4UhADaxAkJxAkJRBGKhBYJyARZyAFFyAFdyAYQCBHOSB2N9-bf_9_-_9_9f3__f_GevcQI1YQITRQITRQI2QQI2QQInhQIzRQI4QgEjVgEFewEkUwEkUwEHJwEiRwEiRAFWNAFWNwF4IxAGJxAGhxAiVBB4NhBFOyAVYyAUFyAUdSBnNDBhcdHt_-7_9o2_7891fQz7nvIQI2QQI4NQIDShAnNxACZxA0JxAoQBBGOVHt7_7v_r3fPjjhm_27nvOQI2QQIjVgE2UwEChAFjhgFkcgFXJhAjRxAkgxAFJBB2ghByRyAYFkBHGZH79_33_e7_uhDj7vf-tvMQI2UwEYJwECSAJjhgFnQhAjVhB1JyAUFyAYQCB2giBBdkBHKZH79_33_e7_uhDj7vf-tvMQI2UwEYJwECSAJjhgFnQhAjVhB1JyAUFyAYQCB2giBBdkBHK9-f---_v_---fnte_s91vbQI1YQITdQIjRQI4QgETRgEFOgE2QwEkUwEIJwEiRAF4UhA2chAjhhAjVxAkUxAHKRB2RhBChhB1JhBXRCB2UDBiVUB3EUBzZUBoYkB4FkBHW9-_f7__e__-vj_93f_99vOQIjRQI3QgEWNwEoJwEGSAFjhAF3YhA1NxAHKxA4RBBjdBB2gyAYFkBHG9-_f7__e___vj_93f_99vOQIjRQI3QgEWNwEoJwEGSAFjhAF3YhA1NxAHKxA4RBBjdBB2gyAYFkBHG9-_f7__e__-vj_9_f_99vPgE1gwECVAFjhAF3gAFzVQFmghAThxAkUBB2URByhyAFGkBHW0BoVlBYQ1BBh9-_f7__e___vj_9_f_99vPgE1gwECVAFjhAF3gAFzVQFmghAThxAkUBB2URByhyAFGkBHW0BoVlBYQ1BBhZH79_33_f7_uhDj7vf_9vMQI2UwEYJwECSAJjhgFnQhAjVhB1JyAUFyAYQCB2giBBdkBHKZH79_33_f7_uhDj7vf_9vMQI2UwEYJwECSAJjhgFnQhAjVhB1JyAUFyAYQCB2giBBdkBHK9-_f7__e__-vj_93f__9vPgE1gwECVAFjhAF3gAFzVQFmghAThxAkUBB2URByhyAFGkBHW0BoVlBYQ1BBh9-_f7__e___vj_93f__9vPgE1gwECVAFjhAF3gAFzVQFmghAThxAkUBB2URByhyAFGkBHW0BoVlBYQ1BBh9-_f7__e__-vj_9_f__9vPgE1gwECVAFjhAF3gAFzVQFmghAThxAkUBB2URByhyAFGkBHW0BoVlBYQ1BBh9-_f7__e___vj_9_f__9vPgE1gwECVAFjhAF3gAFzVQFmghAThxAkUBB2URByhyAFGkBHW0BoVlBYQ1BBh9-_f39_uv9-vj_f3__9_vKQIjRQI2NQI3QwEGSAFjhAF3YxA4RBBjdBB2gkBHG9-_f39_uv9_vj_f3__9_vKQIjRQI2NQI3QwEGSAFjhAF3YxA4RBBjdBB2gkBHG9-7_39_uv9-vj__3__9_vQQITZQI3QgE1NwEHJwEGSAFjhAF3YhATRxAkUxA4RBB2gBBXNBB1ZRBiRyAFFkBHG9-7_39_uv9_vj__3__9_vQQITZQI3QgE1NwEHJwEGSAFjhAF3YhATRxAkUxA4RBB2gBBXNBB1ZRBiRyAFFkBHGdHLvv3-7bE7e9-um7i090IgE2QgE4NgEDShAnNyABZyA0FyAYQCBGOZF3xQxwo4OmqhjDwIa4O2IwElQwEoJwECSxAWJyABVyAkFyAYQDBFKZF3xQxwo4OmqhjDwIa4O2IwElQwEoJwECSxAWJyABVyAkFyAYQDBFKZFPMKu3r9PmqhjDD3Z-f2IwElQwE4JwECSxAXJyABVyA0FyAYQDBFKZFPMKu3r9PmqhjDD3Z-f2IwElQwE4JwECSxAXJyABVyA0FyAYQDBFKZF3xQx0s6v3uhjDwIa-f2IwElQwEoJwECSxAWJyABVyAkFyAYQDBFKZF3xQx3v_v3uhjDwIa-f2IwElQwEoJwECSxAWJyABVyAkFyAYQDBFKZF3xQx3v_v3uhjDwIa-f2IwElQwEoJwECSxAWJyABVyAkFyAYQDBFKZF_97_3v_v3uhjDz_b-f2HwFWRxBlJxBCayBWU1BIZ2BkUHCRZZF_97_3v_v3uhjDz_b-f2HwFWRxBlJxBCayBWU1BIZ2BkUHCRZZF3xQx3v_v3-71-HTd-f2QgEzRgE4QwElQwEnJwEGKAJ3UwF4IwFCShAHOxAYJyABVyAEeCBzVCB4cyBYM0BFKZFPNr-3r_v_-53_3_jm12SgEjRgEzRgEHOgE4QwElcwESRAJjVAJzVAJ4UQF2chA2QxAlQBJ2UyABSCBzhUBod0BShlBXQZF3xQx3v_v3-53f3bnm12KQIHOgE4NwElQwEnJwECSxAWJyABVyAkFyAYQDBFKZFPNr-3r9n__53f3bnm12IQI2UQI4NQIDWhAnNxASZxA1JxAoURBGOZF_97_3v_v3-53f3_nm12PQIjVQIHOgE2QgE4NwElQwEnJwECSgFzJhAjRhA2UhBXJyABVyAYQiB0FDBFKZF_97_3v_v3-53f0s--_2OQIjVQIGOgE2QgEoNwElQwECSgFzJhAjRhA2UhBXJyABVyAYQiB0FDBFKZF_97_3v_v3-53f3__-_2NQIjVgE2QwElQwEoJwECSgFzJhAjRhA2UhBXJyABVyAYQiB0FDBFK9-7____t__9e_b-99f_f3yQIlRQIHSQI4QgE1hgE4RgEGeQFkgwFShwFGhwJDVwJ2UwNkVAGmcAGkNAGHVAK0ZAK0ZhATRxQodBB2IBB3YRBnJhB1hhJXhxJlRBCCNBC0NBKTdBKFdyQ4VCB3ECB1FSN4RCCDZCG0cDBSFDBxJDFShjBHGDCnEDC0FDGnJUBjgkBYMkBYMkFygkFygkFng0BBa0FFKVHv7_-v9_71_W9_7v3_f3TQIjhQIjRQI2UQI2UQI4QQIDWwESZwEoUAFzVAF4UQFGOhAjVxAkYBB3YhBCWyAWFUB4ZkBVclBBhVHv7_-v9-71_W9_7v__f3jQIjVQIjVQI3QQIDSQI4UQI4UgE2NwEkUwECZwElYwElYwEXJwEyZwEyZwECWwECWwEoYwEoYAF3UAFDWQFoNQFoNhAGOxAkYxAHVyAhhyAWdDBVgDBhhDBxVDBXYTBScjB4JjB4RUBHOVHv7_-v9_71_W9_7v__f3TQIjhQIjRQI2UQI2UQI4QQIDWwESZwEoUAFzVAF4UQFGOhAjVxAkYBB3YhBCWyAWFUB4ZkBVclBBhVHv7_-v__2f_W9-__z_33NQI2cQIjVQIHOgE2UgEzVgE4UgFXJxAFKyARhyAWFyAldSB4NiBXMZHvN__1_9_X_5__9_zn_3VQI2UQI2UQIzVQIzVQIHOgEjVgE3YwESZwElQwEnUwECSAJjhAJ2UQF2NhA4YxASZRBzZiBUgiBHVkBFKlBhc"
theorem badCases1_ok : badCases1.all Impossible.ok = true := by decide +kernel
def badCases2 : List Impossible := records 2 "ZHvN__1__-3_5f_9f3n_3VQIjVQI4NQI4UgEjRgEGOgEGOgE3QwElYwEYJwEyVxAlYRBoNyABdyAWcyABaCBnNDBSZTBWgTB0ZjB4JjBHWZHvN__3__-3_5f_9f3n_3SQIjVQI4NQI4UgEjRgEGOgEGewElYwEYdwFygxAlYRBoNyABaiBHNDBSZTBWgTB0ZjB4JjBHWZHvN__3__-3_6_-7v3n_3WQIjVQI4NQI4UwElYwESRQFoNhAjRhAGOhAGexAlYxAlQxAYdxBygyAhhiB0FiBHNDBSZTBHFTB0ZTBYYjB4JjBHW9-_f7___7_9e_Z-7_rv_3tQI4RgEoRgE4VgM4RgNHhAGmUAGyZhUGehBCWhJzhBCkMBCkMBCHNBCHNBCHNBK1cBKHVBOGViFHhyBRhyBRhyBTZyBFhyBFhCC0cCC0cCCWQjF4JjFHSjFoQjRHWzBoVDCyVDGnJDGnUkBjckFyN0BSYECxVECxV2FCWGCFNHCUUHCUUHK2U9-_f7___7_9e_b-7_rv_3dQITZQI1cQITRQI2QgE1QgEWdgEjRgEHWwEmUwEyVQFChQFmQgF0JhAodxAkgxAihxAGdBBHOBB4VRBnRhBXJyA1hSBxYyBTgTBmgTByZjB4FjBHWUBGG9-_f7__e___f_bu7-vv_3SQI1YQITdwEkgwEihwEHZAFGOAFoVQFChQFmQxAChxAmgxAkdBB4NBBHWRBkgRByRSBIFjBHG9-_f7__e___f_bu7_vv_3NgETRgElhwEmgwEyhwEHJhA1QhAXhxAkJSBIFiBBOyBTgjB4JzBGK9-_f7__e___f_bu7-v__3NgETRgElhwEmgwEyhwEHJhA1QhAXhxAkJSBIFiBBOyBTgjB4JzBGK9-_f7__e___f_bu7_v__3NgETRgElhwEmgwEyhwEHJhA1QhAXhxAkJSBIFiBBOyBTgjB4JzBGKZHvN__1_93f_79-7_Tlr5MQI2UQIzVAJ3UAJDWhAnNxASZRBzZyAUcCB4cUBGe0BlglBBdZHvN-v3_-7veZ--kkv9f6OQI2UQIzVgEoNgE3QgEDSAJ3UAJDWxASZRB2NyAkFyAYQDBlgTBBdUBHOZHvN-v3_-7veZ--kkv9f6OQI2UQIzVgEoNgE3QgEDSAJ3UAJDWxASZRB2NyAkFyAYQDBlgTBBdUBHOVD3Rhxuf__bPjjDYIy8f7IwEkUwEChwElJxAkgxAGJxASRyAoFDBFGVD3Rhxuf__bPjjDYIy8f7IwEkUwEChwElJxAkgxAGJxASRyAoFDBFG9-7____t__9uj__vv_-f7qQQ2hAJXhQFnQgN0hgNHVwFGVwJDSwJ4YwNlhAGlRAGWdAGWdBBnhRByNRJ2RhN0hxB0YxBlhxRWhxRWhBC1RyEFZCNoVSN2RyBGVyBoVDFSdDFldDJHWzBBV0BTZ0BTZ0FoNEG1NEK1ZlBHhlFkc1B2I1BUI1BEa1FEKHCmQ9-bf_9_-___rD_7_u7267SQI1cQIzhQITRQI2QgEjdgE3gwEkUwE0JwEIJwEiRAFWNxAGJxAyVxBFOyAUFyAXYyBoNzBhg9-_f7___7_9uj__3_7997aQI1cQITRQIjRQI3QgE1ggEzhgE1QgEWdgEWdgEjRwEGSwEodAFThAFnVQFmQQFHKQF4RgF0JgFHNRBnJyAXFyA1ZSBxYSBzFyBGOzBYI9-_f7__e___vj_f3f_997QAJThANYdQJ4ZwJFSAGlJBJ1hBJ2UBJnhRRGeBCWRCB1ECCnVUBDGlBzJlB4I1FGK9-_f7__e___vj_f3__997NgE2ggEzhgElNwEkUwEHhhAXNxACVxAkhiB4NyBGODBFGjBhgzBYI9-f___7u_9_7f_v_t_2-7bQITZQITZQI1gQI4QgEjhgE2UgEDSwEHJwEEKwEmQwEmUwEyVAF4YQFoJgFYJhAzVhA3YhBEKyARZyAXUCBFaSBhdSBIZiB4FiBHWTB2JkBYI9-f___7u_9_7f_v_9_2-7aQI2NQI2NQInhQI4QgEXNgEXNgE1hgEjVgEDSwEmQwEmUwEyVAF4YwF4IhAzVhA3YhBEKyARZyAXUCBFaSBhdSBIZiB4FiBHWTB2JkBYI9-_f7__e___vj_f3f_9_7NgE2ggEzhgElNwEkUwEHhhAXNxACVxAkhiB4NyBGODBFGjBhgzBYI9-_f7__e___vj_f3__9_7NgE2ggEzhgElNwEkUwEHhhAXNxACVxAkhiB4NyBGODBFGjBhgzBYI9-7__9_uv9-_-_3-3Wtb8PQIjRQI3QgEXNgE1ZgEDWhA4NBBXZhBCdyAVgyAUZyAnFCB1YSBGOiBzFUBhY9-___9_uv9-_-_3-3Wtb8SQI2NQIoNQIzRgE1QgEXZwE0JwEoQgFChhAHOBB1ZhBkcyABhyA2FiB3EiBYRDBoJUBSYkBDK9-7______9v989Be_z7f8QQITRQIjRQIGOQI4QgE1QwEkUwECSAFYNgFjcgFCdyAUZCB1YiB1NiBXRjBHJkBzJ9-7______9v989Be_z7f8QQITRQIjRQIGOQI4QgE1QwEkUwECSAFYNgFjcgFCdyAUZCB1YiB1NiBXRjBHJkBzJ9-f______9v9fv_-717f8bQIGOQMGSQQGWQFGOAGDZhAoRBC0YBKnNBS2VyUHaiFINCG0VjJHhDGldEC1FECXZlBDe1J4YFC2cFG0IFK0ZFK0ZGCTJGCFdGG1cGKTRHGTZ9-_______9v9fv_-717f8TQIGWgEoRRBGNRBEOBK0VCBlFCBYFiBXNiB1hCGDVCG3QCOGdTFGKkFocEGiVFG0Z2JDhGK1QGOHV9-f______9v9_v_-717f8VQI1cQIGWQM0VgEjdgMHagMIZAF2IhAYRBBlJRBGNRBEOyQHaCFodyNFhyNWRjFFezRYZDGWRDKUdDKlR1JIN9-_______9v9_v_-717f8dQMGWwEkVwEIVAFGKhQYdhU2hhBFdhN4VhN4VBCUZBOnVCBGWSFkhSR2hiNXhCG2UjBYJDCldDGyV0FYN0FFa0JFOEGmcFGnJ2Fjg2FSh2FDJ2JIVGG1I9-f______9v9_2_-717f8ZQIHOgE2cgE1QwEiVwEiVwE2VwEHWwI1ZgFjgwFjYhAYRyAFZCB1ECBDGiN1hCCkVTBGSTBodjJHVDCWJDKUdEK1YEOXZGCCdGCkM9-_______9v9_2_-717f8VQIoVhAGSRBiNRBoMyQHWiB1NiBXhyNFhCOkdTFoJUBHGUB4JkFCe0FFKEGmUFGHZ2J0gGKTRGO0VHGUZHKFZ9-f______9v9_3_-717f8jQIGOQQoVgEFSwECVwI0ZQFkNQFmMQFoNwJGOAGjcAGCZAGCZAGCZAG0YAG0YAK2UBBTJhBkcyAYYCB1EiB0NiBINyBDayRWhCCHVTBoRjBUJjBFKjBBKkJzV1JEaFC2QFKHZ2FkgGCCd9-_______9v9_3_-717f8cQIGOgEnRgE4RgFFhgJHWAK2VxAGWhBUdyUHaiBIVCCkVCCnVDCWJDKFdDKkdUB4ZlFDelJId1BEK1J0YFCDJFG2c2Blg2F0U2FTh2JDWGCCVGC1I9-f______9v9_-_-717f8ogMHZgMEawE2VAFTJAFlJgF0gxAHVBJDWCBjFSF2NSN2RSN2RiBHNiBEeiFXhiFIViNXRCGkVTByFTBoEjBFKzBoUzJkVDCWJDCyVDG1RDGnRkJ3U0J2gEGXJEGmMEGyNEO1ZlJDS1FiR1JIN2FlMGC0cGGDdHKUN9-_______9v9_-_-717f8gQIGWQMnVQMGSgEoRwE2VwEoVAFDKQFHOxAGVhB0gyQ4ZCBDGCBoVSN2hiBEWDBYIDBBWDJnhDV2hjFFKjRYdzBGJzBkhUNHakBoM0J2gEGmU1Fih1FmM2JIVGCSdGCFd9-f______9v9f__-717f8lgEGSwEnVwIIVAF4IAGycxA0VhBjchNHSxBCZxBkgBCjcBCCdBS2ViFEeyBWhTBHFTBoJjFFKzRFaDCnEDGnUkBCGECWNEC1NlF4c1Bih1NIZ2BlQGGCdGGDdGGDdGK3QHCyYHCyYHCkYHGkYHGTZ9-_______9v9f__-717f8bAFGKwJGSAKDZRBoNhBFdxJGOxJoVBCTdyAHWyB4YDJ2VTJGezJlhDCWQkBCOkJXh0JjVECxNlF4clJ4QlJEeFGjJFKjd2BkE2FjgHGUNHGFZ9-f______9v9___-717f8hQI2NQIoNgEjdgEjdgE2ggE2UgEDSwEmgwEmQwEiVwEiVwEoUgFCdgFkgwFygyAHSyAHWCBoNCBGWCBGeSB2NSBnRiB1RyB4QDB2JDBnhTBoJjBYRzBCSUB4JUBHakBzVkBoU9-_______9v9___-717f8TAFnJAF4JxAGWhB0gBCDZCBoVSB2RSBnhCG3QCOGVTFGezBGhzBkVDGyV0JYNFC2IFCjdGK1cHGjU9-ff39___9___3_-_17f8SQInNgE1QwEiRwFjghAWNxACVyAVYSBxgSBUgyBDSDBhVTBoJTBGSzBoQUBHKUB4N0BYJ0BFO9-ff39_v_9__f__-_17f8eQI1cQITRQITRQI2QQI2QQIoNQIDSgE1NwEkUwEiRwEIdAFWNAFWNAFDeQFnQwFyghAlNxAkUyARZyAHSyA4VSBTcSBBdyB4QDBSgDBRhDBWUTBGKTBoR0BFK9-ff39___9__f__-_17f8dQITdQI1QQI1QQIjRQIjRQIGOQI4QwECVwEmQwEEeAFlNAFlNAF4cwFjgwFShhAWNxACVyAVYyA4RyAHWyBDSyB4UDBhgDBVgDBhVTBoJTBGS0BYJ1BEK9-ff39_v_9_____-_17f8aQITdQI1QQI1QQIjRgE2ggEXNwECVAFlNAFlhQFyRgFkgwFjghAWNxACVyAVYyAHWSBxcSBUcyBDSDBhVTBoJTBGSzBoQUB4N0BYJ0BFO9-ff39___9_____-_17f8ZQITdQI1QQI1QQIjRgE2gwECVAFlNAFlhgFkgwFjgwFShhAWNxACVyAVYyAHWyBDSyB4UDBhVTBoJTBGSzBoQUB4N0BYJ0BFO1BEK9-ff39_v_9_7_u_qV27f8RQI1cQITRQInNgEjhgE1NAFWhQFnQgFChhA1QhAWNxAkJyA4VSBTcSBBdSBBOSBYQUBHK9-ff39_v_9___u_qV27f8RQI1cQITRQInNgEjhgE1NAFWhQFnQgFChhA1QhAWNxAkJyA4VSBTcSBBdSBBOSBYQUBHK"
theorem badCases2_ok : badCases2.all Impossible.ok = true := by decide +kernel
def badCases3 : List Impossible := records 2 "9-ff39___9___u_qV27f8SQI1QQIzRgE2gAFlhgFkgwFChhAWdhAYNhAFexACVxAkdBBDWBB4chBjcyAHGyB4EUB4F0BFG9-b______9v9f3_qd37f8OQI2NQIoNgETRgEFOwEkUwEIdAF4UAFDewFygyAHSCBThyB4QUB4J0BFK9-f______9v9f3_qd37f8VQIoNgETRgEFOgEFOgE2UgEYdwEkUwEIJwEiRAF4UAFDeyAUYyARZyAHWSBTgSBBhSB2NyB4QDBnJUB4J0BFK9-ff39_-_9_7_3_-737f8cAJldQFGOgFyggFThgJUNwFThAKjVRJHZhJ4VxB0YxBFhxNoRCBWFCNGWSF4ZiBVMiBIViF3UCOkVDCnYkBTIkBxVEG1Z1BEaFChJFGHZGCSFHG0Y9-ff39___9_7_3_-737f8cQI1gQITRQITRQI2QQI2QQIoNQIzRgE1QgEFOgEjVwEkUwEkUwEiRwEiRAFWNAFWNQFoQwFChhATRxAGJyAUYyAHSCBoNCBGWSBhRyB4QUB4J0BFK9-ff39___9___3_-737f8ZQMnVQMGWgEYdgMIZQJDhQJ0hgJ4VwJGWAGkcAGDdAK3UBJjVRBCNxB1gyAXZCBDGCBoFSFDazBoYUBxYUBDaEC1ZFCWIHCUFHG0Y9-ff39_v_9_7f__-737f8VQI1cQI2NQIDSgEjRgE4QwEEKwEmUwEyVwEIdAFDeQFnQwFygyAUYyARZyAHSCBoNSBTcSBBdyB4QTB2J0BFK9-ff39_v_9__f__-737f8SQI2NgEjVwEkUwEEKwEIdAF4UAFDewFyghATRxAGJyAUYyAHSCBoNCBGWSBhRyB4QUB4J0BFK9-ff39___9__f__-737f8SQI2NgEjVwEkUwEEKwEIdAF4UAFDewFyghATRxAGJyAUYyAHSCBoNCBGWSBhRyB4QUB4J0BFK9-ff39_v_9_7___-737f8UQI2QQIzRgE2ggEjVwEkUwEiRAFWNAFlhgFkgwFChhATRxAGJyAUYyAHSCBoNCBGWSBhRyB4QUB4J0BFK9-ff39_-_9_7___-737f8WQI2QQIzRgE2ggEjVwEkUwEHhwEiRAFzhAFWNAFlhgFkgwFyghATRxAGJyAUYyAHSCBoNCBGWSBhRyB4QUB4J0BFK9-ff39___9_7___-737f8UQI2QQIzRgE2ggEjVwEkUwEiRAFWNAFlhgFkgwFChhATRxAGJyAUYyAHSCBoNCBGWSBhRyB4QUB4J0BFK9-ff39_v_9_____-737f8UQI2QQIzRgE2ggEjVwEkUwEiRAFWNAFlhgFkgwFChhATRxAGJyAUYyAHSCBoNCBGWSBhRyB4QUB4J0BFK9-ff39___9_____-737f8UQI2QQIzRgE2ggEjVwEkUwEiRAFWNAFlhgFkgwFChhATRxAGJyAUYyAHSCBoNCBGWSBhRyB4QUB4J0BFK9-ff39_-_9_Ljb--_37f8VQI1QQIjRQIjRQI2NQI3QwEChwE0JwEmQAFThAFlNAFlNAF3UhAWNxACVyAVYyA4VDBhVTBkgTBnJTB2RUBHO9-ff39___9_Ljb--_37f8RQI1QQIjRgE2cwEChAFThAFlNAFldgFkchAWNxACVyAVYyA4VDBhVTBkgTBnJTB2RUBHO9-ff39_-_9_7_3_-_37f8eQI1gQITRQITRQI2QQI2QQIoNQIzRgEFOwEkUwEHhwEiRAFzhAFWNAFWNQFoQwFyghAlNxAkUyARZyAHWSBTgSBBhyB4QDBScDBRdDBWUTB2JTBnRUB4J0BFK9-ff39___9_7_3_-_37f8cQIThQI1QQI1QQIjRQInNQIGOgE2cgEYNwECVAFlNAFldQFCSgFkcwFjghAWNxACVyAVYyA4VSBxgSBUgyBDSDBhVTBnJTB2RzBoQUBHK0BYJ0BFO9-ff39___9___3_-_37f8MQITRQI3QgFCdwFkghAlNxAkUBB2UyAxZyBDaUBXY0BYZ2BCh9-ff39_v_9_7f__-_37f8WQI2NgETRwEEKwEmQwEIdAF4UAFDewFyghAlNxAkUyARZyAHSSBTcSBBdyB4QDBSgDBRhDBWUTB2JTBnRUB4N0BFK9-ff39_v_9__f__-_37f8YQITdQI1QQIjRQIGOQI4QgE2cgETRgEXNwECVwEmQwEEeAFlNAFldAF4cQFyRwFjghAlNxAkUBB2UyAxZyBDaUBXY0BYZ2BCh9-ff39___9__f__-_37f8QQITRQInNQIGOQI4QwEEeAF4cgFCdwFjghAlNxAkUBB2UyAxZyBDaUBXY0BYZ2BCh9-ff39_v_9_7___-_37f8QQInNgE1QwEiRwFjghAWNxACVyAVYSBxcSBUcyBDSDBhVTBnJTB2RzBoQ0BYJ0BFO9-ff39_-_9_7___-_37f8bQITdQI1QQI1QQIjRQIjRQI2NQI3QwECVwE0hwEmQAF3gAFlNAFlNwFjgwFShhAWNxACVyAVYyBDSyB4UDBhcDBVcDBhVTBnJTB2R0BYJ1BEK9-ff39___9_7___-_37f8XQITdQI1QQI1QQIjRgE2cwECVAFlNAFldgFkcwFjgwFShhAWNxACVyAVYyBDSyB4UDBhVTBnJTB2RzBoQ0BYJ0BFO1BEK9-ff39_v_9_____-_37f8WQITdQI1QQIjRQI2NQI3QgE2cgETRgEXNwECVwEmQAFlNAFldQFyRwFkghAlNxAkUBB2UyAxZyBDaUBXY0BYZ2BCh9-ff39___9_____-_37f8MQITRQI3QgFCdwFkghAlNxAkUBB2UyAxZyBDaUBXY0BYZ2BCh9-f__9___9v9-v7Uuzfv8YQITRQI2QQInNQIGOgE2cgE1QgEjRgEjVgEzRgE4QwEidwEmUwEnUwECWAFWNhBjgCB4ZiBBhiBXRTBHajBVgjB0VUBSYUBxY9-f__9___9v9--7Uuzfv8YQITRQI2QQInNQIGOgE2cgE1QgEjRgEjVgEzRgE4QwEidwEmUwEnUwECWAFWNhBjgCB4ZiBBhiBXRTBHajBVgjB0VUBSYUBxY9-f__9___9v9-_7Uuzfv8YQITRQI2QQInNQIGOgE2cgE1QgEjRgEjVgEzRgE4QwEidwEmUwEnUwECWAFWNhBjgCB4ZiBBhiBXRTBHajBVgjB0VUBSYUBxY9-ff39_v_9__-_7Uuzfv8SQI1QQIjRQInNQIGOgEzRgE4cwECVwEmQwEnUwECeAFlNhAWNhA3QxAkJxAyVxBjgyBIFzBFG9-ff39___9__-_7Uuzfv8SQI1QQIjRQInNQIGOgEzRgE4cwECVwEmQwEnUwECeAFlNhAWNhA3QxAkJxAyVxBjgyBIFzBFG9-_______9v9fv_e_zfv8eQI2NQIoNgE3QgEDSwEEKwEyVwEoUwEIZAF4UAFDayAGWCBHOCBHWCB4ZSBnNSB2RiB1NiBXRDBSgDBRhDB2JDBnVTB4JTB4RTBHajBHJjB0VjBoUUBoJkBFK9-_______9v9_v_e_zfv8jQI1gQInNQInNQIGOgEzRgE4QwEnUwEnUwECWwECWgFycgFkchAFahAYdxAyVRBoQhBChxBjgyAoVyAGeCB4ZSBnFSB2NSBYMSBBSTBHKTBHKjB0JzBFGzBYJUBGGUBoJkB3IkBYFkBFK9-_______9v9_2_e_zfv8bgEHSwE4VgN4RxBkgxBDhBCCdBC0cCBHWyNWRTByFTBoEzFYZzJFaDCXFDC1JDKFZDK1RDKXZUBGOkBYNECldEGnMEGyV2BDV2FSN2FlQGC0c9-_______9v9_3_e_zfv8dQI1gQInNQInNQIGOgEzRgE4QgEFagEYdwEnUwECWwECWQFoQgFycgFkcgFChwFjgyAoVyAGeCB4ZSBTgSBBhSB2NTBHKTBHKjB0JzBYJUBoJkB3IkBFK9-_______9v9_-_e_zfv8WQIoRQM2RwEHVwEEWgFygxIEWBB4JBJ4cBCjYyEoViFDWyNWhDF1hTBHSDGWR0FoU0NFaEOWd1JDZFKzZ2J4UGCyU9-_______9v9f__e_zfv8bgE3QgEDSwFlYwJoRAGycAGTZAKnNAK2RRB2NRBoNyBlNyBEaCCHZTJHaDG1RkBYJkJYdEOldlBEe1Bmg1F4YFKzZ2BCF2Fyg2FDJGKHNHGTR9-_______9v9___e_zfv8QQI2NQIoNgE3QgEDSwEyVwEoUCBHaiBXNiB1RTB4ZjB0JjBHVjBoQjBCWkBYJkBFO9-b___7_39v9-_3Uu3fv8LQIzRQI4QgE3QgEDShAzhBBYdxBChyAUgCB1cCBHOUBhc9-f__9___9v9-u7Uuz_v8OQITRQI2QQIoNgE2cgEjVwEkUwEidAFWNhAFaxAIZhBjchBygiBXFjB0F9-f______9v9d33-73_v8VQI1QQIjRQIGOQIDSgE1QgEYNgEjVwEEKwEEKwEmQgFCdhA4UxACVxAoQBBFOyABSCBoNCBGWSBUgiBXRkBzJ9-_______9v9d33-73_v8UQI1QQIjRQIGOQIDSgE1QgEYZwEEKwEEagFjggFCdhA4UxACVxAoQBBFOyABSCBoNCBGWSBUgiBXRkBzJ9-_______9v9-u7-73_v8YQI1QQIjRQIGOQIDSgE4UwECVwEoQAFFOgFjcgFCdhA1QhAYZxAEKxAEahBychBjgyABhCBoNCBGWSBYQiB1FiBXRjBHFkBzJ9-f______9v9d33-_3_v8XQI1YQI1QQInNQIGOQIDSgE2cgEYNgEYdwECVwEidwEEegFlcwFjgxACVBBFOyAYUSB2NDBRhDBnVTBHKTB4RjB0VlBnM9-_______9v9d33-_3_v8WQI1YQI1QQInNQIGOQIDSgEYNgEYdwECVwEEegFycgFlcwFjgxACVBBFOyAYUSB2NDBRhDBnVTBHKTB4RjB0VlBnM9-ff___739_9d33-_3_v8TQITdQI1QQI1QQIoNQIDSgETRgE2UwEIJwEnUwECWQF0JxACVxAkJxAoQBBFOyARZyAYUSB2NTBHK9-_______9v9-u7-_3_v8aQI1YQI1QQInNQIGOQIDSwECVAFFOgFlchAYNhAYdxACVxAEehBycxBjgyAVgSBnFSB2NiB1FDB2FDBnVDBBWTBHKTB4RjBHFjB0VlBnM"
theorem badCases3_ok : badCases3.all Impossible.ok = true := by decide +kernel
def badCases4 : List Impossible := records 2 "9-ff39___9_7-_7Uuz_28SQITRQI2QQInNgEDWgE4cwEkUwEiRwEoQwECeAFWNhAlhxAGhhBygxBjgSBHGyBYFDB4FzBEG9-ff39___9__-_7Uuz_28SQITRQI2QQInNgEDWgE4cwEkUwEiRwEoQwECeAFWNhAlhxAGhhBygxBjgSBHGyBYFDB4FzBEG9-f---_Pb9-Jjb-e_z_28OQMnVQM0VhMIZhMFaBB2IBBlhRJ2chBTdTF2hjFXhEGldHC0IHCDVHK0Y9-ff39___9____3-_1_28dgEYRAFlJgNFhAG0cAGTZhAGSxQYZRBCNRJDahBkghBSdhBlMxJGWBCCdBClYBKnVCBoFDFHajBUgjBRJzBEG0B4YlFDSlJ4QFGyZGCDdGGkcHGCZHG1Y9-ff39___9__9__-_1_28YQMGWgNFhAGTZhA2QhMFhhBSdhBlMhBlMhJ0gxJGWBKGNBKnVyARZDFHaTBiFjBUgzFIZlFDJlFEKFGyZGCDdGGycGGkcHG1Y9-ff39___9_____-_1_28YQI1cQI1QQIjRwECVAFlNwFlghAWNhAWhxACVxAkhhBjgxBygyAVYSB4FSBHOyBFGDBhVDBHGDB4VTBoJTBGSzBIFzBEW1BoM9-ff39___9_7__3-73_28cQITRgEWRAFjJgFjcgJ1NgJYNhA1QhAlhBJFORBCNRBmQRJDZhBSNBKnRCBTFiBEGiNIViRXhCG1NCGkVCO1ZDFHajBYIUFmgkBBWkBoMkFCe0F4Y9-ff39___9____3-73_28dQIThQI1QQIjRQIGOQIzRQI4QgE2UwECVwEmQAFlNwFjgwFChhAlNxAkUBBYNRBEKxBygyABZCBGOCBoVSBWQSB4FSBHSyBFGyBYRDBHGDB4JzBIF0BDK9-ff39___9_79__-73_28eQI1QQIjRQInNQIzRgE2UwECVwEmQAFlNwFjgwFChhA1QhAWNhADWhA4cxAkJxAkJxAoQxACeyABZCBGOCBoVSBWQSB4FSBHSyBFGyBYRDBHGDB4JzBIF0BDK9-ff39___9__9__-73_28eQI1QQIjRQInNQIzRgE2UwECVwEmQAFlNwFjgwFChhA1QhAWNhADWhA4cxAkJxAkJxAoQxACeyABZCBGOCBoVSBWQSB4FSBHSyBFGyBYRDBHGDB4JzBIF0BDK9-ff39___9_7___-73_28bQI1QQIjRQIzRgE2UwECVwEmQAFlNwFjgwFChhA1QhAWhxAkJxAkhhBjgxBygyABZCBGOCBoVSBWQSB4FSBHSyBFGyBYRDBHGDB4JzBIF0BDK9-ff39___9_____-73_28bQI1QQIjRQIzRgE2UwECVwEmQAFlNwFjgwFChhA1QhAWhxAkJxAkhhBjgxBygyABZCBGOCBoVSBWQSB4FSBHSyBFGyBYRDBHGDB4JzBIF0BDK9-ff39___9_7__3-_3_28gQIThQITRQI2QQInNQIGOQIzRQI4QwEkUAFWNwFjgwFChhAlNhAldxAkUxAGdBBYNRBEKhBycyARZSB4FSBHSyBFOyBYRDBWUDBHGDB4VTB2JTBnRzBIJUBYIUBBO0BDK9-ff39___9____3-_3_28QQITRQI2QQInNgE2cgEjVwEkUwEidAFWNxBjgSBhdyBYFyBFaDBWczBEGzBIZ2Byg9-ff39___9_Ljb--_3_28TQITRQI2QAFWNhAThhAlNhAldxAkUxAkgxAGdhBycyARZSB4FSBHODBWUDBHGDB4VTBChTB2JTBnR9-ff39___9_79__-_3_28XQI1cQI1QQIjRQInNQIGOwECVAFlNwFlghAWNhAWdhA4cxACVxAkdxACehBjcyAVYyBFGDBhVTBnJTB2RzBIFzBEW1BoM9-ff39___9__9__-_3_28RQITRQI2QQIoNgE2cgEjVwEkUwEidAFWNhADexAocSBhdyBYFyBFaDBWczBEGzBIZ2Byg9-ff39___9_7___-_3_28UQI1cQI1QQIjRwECVAFlNwFlghAWNhAWdxACVxAkdhBjcxBygyAVYyBFGDBhVTBnJTB2RzBIFzBEW1BoM9-ff39___9_____-_3_28QQITRQI2QQInNgE2cgEjVwEkUwEidAFWNxBjgSBhdyBYFyBFaDBWczBEGzBIZ2Byg9-f__9___9v9-u7Uuzf_8OQITRQI2QQIoNgE2cgEjVwEkUwEidAFWNhAFaxAIZhBjchBygiBXFjB0F9-f______9v9d33-_1f_8XQI1QQIjRQInNQIGOQIDSgE1QgEYdwEEKwEEegFCdwFjghA4UxACVxAoQBBFOyABSCB4NCBHWSBUgSB2RiBXRDBnJkBzJ9-_______9v9d33-_1f_8XQI1QQIjRQInNQIGOQIDSgE1QgEYdwEEKwEEegFCdwFjghA4UxACVxAoQBBFOyABSCB4NCBHWSBUgSB2RiBXRDBnJkBzJ9-_______9v9-u7-_1f_8ZQI1ggEDWAFFOQFCNQFoMQFoMAKUNhNHWBC0UBCSRyAFhCBDGSF3gDFShDF1hDF2JTBoEzFkJkF3I0Fjh1BiF1Bmg2BDJ2B0gGGTd9-f______9v9d33-_3f_8XQI1QQIjRQInNQIGOQIDSgE1QgEYdwEEKwEEegFCdwFjghA4UxACVxAoQBBFOyABSCB4NCBHWSBUgSB2RiBXRDBnJkBzJ9-_______9v9d33-_3f_8TQIWRQIoRgEFOwIIZQFCNQFoMAK0UAK0UAOWRSBzhDBShjBHhDGUJEChMECmM1BihFCUM2Byg2Blg9-_______9v9-u7-_3f_8cQI1ggEDWQFoMAKUNBNXhBC0UBCSRyAFhCBDGSF3gyRWhDFShDF1hDF1hDFnJDJnhTBoEjF0JjJ0hECTIEGnM1FmQFCxQ2Bjg2B0I2BDV2B1E2BSN9-f__9___9v9-u7Uuz__8OQITRQI2QQIoNgE2cgEjVwEkUwEidAFWNhAFaxAIZhBjchBygiBXFjB0F9-f______9v9d33-_1__8VQI1YQI1QQIGOQIDSgE2cgEYNgEYNgEjVwECVwEidwEEKwEmQgFlcxACVBBFOyAYUDBRhTBGKTBoRjB0VlBnM9-_______9v9d33-_1__8TQI1YQI1QQIGOQIDSgEYNgEYZwECVwEEagFycgFjggFlcxACVBBFOyAYUDBRhTBGKTBoRjB0VlBnM9-_______9v9-u7-_1__8VQI1YQI1QQIGOQIDSwECVAFFOgFlchAYNhAYZxACVxAEahBychBjgyAVgiB1FDBBWTBGKTBoRjBHFjB0VlBnM9-f______9v9d33-73__8VQI1QQIjRQIGOQIDSgE1QgEYNgEjVwEEKwEEKwEmQgFCdhA4UxACVxAoQBBFOyABSCBoNCBGWSBUgiBXRkBzJ9-_______9v9d33-73__8UQI1QQIjRQIGOQIDSgE1QgEYZwEEKwEEagFjggFCdhA4UxACVxAoQBBFOyABSCBoNCBGWSBUgiBXRkBzJ9-_______9v9-u7-73__8WQI1ggEDWAFFOQFCNQFoMQFoMAKUNBC0UBCSRyAFhCBDGSF3giBXFyFWRyRWhDFShDF1hTBoE0FjhlByF2Blg2FUh9-f______9v9d33-_3__8KQITRQI4QhADWxAkUBBYNSBhhiB1hDBWgjBHh2Byg9-_______9v9d33-_3__8KQITRQI4QhADWxAkUBBYNSBhhiB1hDBWgjBHh2Byg9-_______9v9-u7-_3__8OQITRQI4QgEDWwEkUAFYNgFychBjcSBBaiBXFiB1hDBYYjB0FjBHh2BygZD3xgx0c-vXrijDoIq6f9IwElQwEWJwECSxAoJyAUgyAGFyARRDBFKZD3xgx0c-vX74t8fjv6f9SQIzZQI4YgE3QgEDSwESRwElJwEoQAJ3UAJDWxAmcxACahB4NyABdyAkFyAVQDBSdDBoUUBHO9-b_39_v__37933__v_09cQI1YQITRQI2QgEXNgEzRwEkUwEiRAFWNwFoMwFCShA1QhAlNhADahA4cxACVxAoQxACeBBFOBBYZRBmQhB4JhBHSxBGKxBoRyAUFyAUFzBIF0BDG9-b_39_v__37_33__v_09bQI1YQITRQI2QgEzRwEkUwEiRAFWNwFoMwFCShA1QhAlhxACVBBFOBBYZRBmQhB4JhBHSxBGKxBoRyAUFyAUhSBTgyBxgDB4FDBHKzBIJ0BDG9-b_39_v__3793___v_09iQI1cQITRQI2QgE1QgEjRgEjRwEidwEmUwEmUwEyVAFWdQFnQwFoMwFCShA2QhADahA4cxAiVxAoYxACehB4JhBHOxBGKxBoRyAUYyARZyAUFyAFdCBnNTB2JjB1FzBIFkBnE0BDG9-b_39_v__37_3___v_09cQI1cQITRQI2QgE1QgEjRgEjRwEidwEmUwEmUwEyVAFWdQFnQwFoMwFCShA2QxAiVxBGOxBoRyAUYyARZyAUFyAFdCBnNTB2JjB1FzBIFkBnE0BDG9-bf_9_-___rD_7_u7229SQI2gQIzhQI1QQIjRgEThgE3gwECVwE0JwEmQAFlNxAkhhB4NxBGOyAFhSBHOyBYNDBSgzBhg9-bf_9_-___7d___7_229ZQITRQI3QgE1QgEzRwEkUwEIJwEiRAFWNhADWhA4YxAGdxACaBBjdhBHKhB4NxBoJxBGSyAUdyAYUCB1cSB4FSBHOyBFGyBYR0Bhg9-bf_9_-___7f___7_229SQITRQI3QgE1QgEzRwEkUwEHJwEiRAFWNxAGdBBjdxBoNxBGSyAUdCB1cyBFOyBYRzBSg0Bhg9-bf_9_-___7d_3___229ZQITRQI3QgE1QgEzRwEkUwEIJwEiRAFWNhADWhA4YxAGdxACaBBjdhBHKhB4NxBoJxBGSyAUdyAYUCB1cSB4FSBHOyBFGyBYR0Bhg9-bf_9_-___7f_3___229SQITRQI3QgE1QgEzRwEkUwEHJwEiRAFWNxAGdBBjdxBoNxBGSyAUdCB1cyBFOyBYRzBSg0Bhg9-bf_9_-___7d_____229UwIUZAFjJAFlNQNkdgNFdBB2UhBDVhB0cSNGSCCXNCC1RTBiFTFCdTJnRUBXYkBhUkBzV2F0gHG0IHGDZ"
theorem badCases4_ok : badCases4.all Impossible.ok = true := by decide +kernel
def badCases5 : List Impossible := records 2 "9-bf_9_-___7f_____229SQITRQI3QgE1QgEzRwEkUwEHJwEiRAFWNxAGdBBjdxBoNxBGSyAUdCB1cyBFOyBYRzBSg0Bhg9-bf3_7_3_37-__V_7_29WwEoRxIFdhBDhhJ0ghNHSyEUdyEGdyNGhCO0ZDB4FDF4JDF4JDFCazBEKDCXYkBxIEKzZlFHK1FjJ2F1g2FUhGGFJZHvN_-1__-3_7d_9_Tl79MgE2QgEoNgEDSwESRwEFKwEoQAJ2UAJDWyAlRDBSZDBoUUBGOZHvN__1__-3_7d_9_Tl79MQI4NgE3QgEDSwEyRwEoQAJ2UAJDWCBnNDBSZDB1JDBoUUBGOZHvN_-3__-3_7_-9_7799bQIjdQI2gQI3UQIDWgEzRgE4QwEnQwECSAJjhAJ4UQFHOhA2QxASRhB4JyAlRyAWdCBjVCB2NiBUgiBHFiB0NDBlYDBXJTBHJTBBSUBoNkBFKZHvN_-1__-3_79-9_7_99lQI4UgE4QwEYRwEyVAJ3UQJzRwFFSAS1ZhAHShMUdhQHWxACSBNFaRB4RRJDehNYRxBjQyUHayBGhyBFOyBoNCCTYCC0cDByFDBXhDBoYDFSZjBYFjBFSDK1R1B0EFCGFGCxIGCzJGCXUHChUHCiVZHvN_-3__-3_79-9_7_99mwFYRwNFSAGlQAGWRAG1NhAoRxBFSxBGKxBoRBCTRBCnJBKTZBO2VyQlhyQXhyU4ZCBDeCFnNiBxhyBkFyBGhyBGhyNkhCG0cDBoczBUhDCVc0B2E0BiN0F1Y0JFa0NoV0NoVEC2EEGWd1JDhFGiNFG2NZHvN_-1__-3_7_-9_7_99SAG1NAO1RAS1ZxAHSxB2QxBoJBCTZBKnNDGHVkFYJlFEKlJ4N1NoRFOGd2FkUGC1JGGCdGKUdZHvN_-3__-3_7_-9_7_99bQIjdQI2gQI3UQIDWgEzRgE4QwEnQwECSAJjhAJ4UQFHOhA2QxASRhB4JyAlRyAWdCBjVCB2NiBUgiBHFiB0NDBlYDBXJTBHJTBBSUBoNkBFK9-bf_9_e__37d3____2-9YQI1QQIjRgE2cgEYNgEjRwECVwEHJwEEKwEmQwEmUwEyVAFlNhA2QhADaxAkJxAkdxAoYhB4JhBHOyARZyAFdiBHFDBScTB2JdHv_-_9__-_99f_9_73_9NQIzRQI4QgEjVgEGOgE3UwEYJwEFSAF4NyAUcyARdyAGVSBnNDB1JdHLvv3-7bE7-9_v37q__9IgE2QgE4NgEDShAnNyABZyA0FyAYQCBGO9-b___7u__379___3e5f-aQI1cwECVANYdQFnMwJEWwNoVxA4RBC3QCN2ViNHVyNkhDBBeTB2RzBFSzJFhUBHK0BoMlB3Q1BjJ1BIZFC0J2BThHCSQHKUNHKUNHKlNZHvN_-3__-3_7f_7_777-bQIjdQI2gQI3UQIDWgEzRgE4QwEnQwECSAJjhAJ4UgF4JhA2QxASRRBHOyAlRyAWdCBjVCB2NiB0NiBYQDBlYDBXJTBBhTB0FTBHJUBoNkBFKZHvN_-1__-3_7d_7_7_7-pwF1QhAnRhMFdhQoVxIkVBJ2VBNYZBNYZRBzJRNHShJThxBjQBCiRBCmUyU4ZiBBeCOWRDB1hDFlYDFyZDFyZDFHaDFHaDFHaDFocTBUgjBFGjBYRzFUJUB3EUB4EkFnM0F1YEGlJEGWNEGWNlBEGlBIdFCGF2FCNGCSdZHvN_-3__-3_7d_7_7_7-pQIjdQI3UgE2QgE2QgEDSgEDSwESRwESRwESRwEFKwEnYwEoQwEoQwEFeAJ2UAJ2UAJzVAJDWAJDWwFoNhA2QhAoNhAzVhAodxBFKyAEGyAWFyAlRyAlRyAlRyAWdCB3UiBHFiB0NDBSZDBSZDBoUDBoUUBGOUBGO1BDJZHvN_-1__-3_7f_7_7_7-eQIjdQI2gQI3UQIDWgEzRgEzRgE3YgE4QwEnQwEnQwEyVwECSAJjhAJ4UgF4JhA2QxASRRBHOyAlRCBjVCB2NCB2NiBYQDBlYDBXJDBXJTBBhTB0FUBoNkBFKZHvN_-3__-3_7f_7_7_7-bQIjdQI2gQI3UQIDWgEzRgE4QwEnQwECSAJjhAJ4UgF4JhA2QxASRRBHOyAlRyAWdCBjVCB2NiB0NiBYQDBlYDBXJTBBhTB0FTBHJUBoNkBFKJHtF_7V9t2z_o81fdji9-IQI2UQI4NQIDWhAnNxASZxA1JxAoURBGOZHvN__1__-3_499f_ji9-MQI4NgE3QgEDSwEyRwEoQAJ2UAJDWCBnNDBSZDB1JDBoUUBGOdHt__799t2__891fdjy9-IQI2QQI4NQIDShAnNxACZxA0JxAoQBBGOZF_9a_3v_-_vhjDz_b_O_IwElQwEoJwECSxAWJyABVyAkFyAYQDBFKZF_9a_3v_-_vhjDz_b_O_IwElQwEoJwECSxAWJyABVyAkFyAYQDBFK9-f---_v_-8uhvfLvf_O_OQI1cwE2VxAiVxBlNSBYYSFjdTBEKTBGGTBHZTB4FTJEa1B2IFCjY2BRNZH79_33_e7_-6_u7n_fX_MQI2UgEjVgE4YwEmQwECagFFKhAGOxAYJxAiRhBoMyAFFjBEG9-_f39_uv9-_9_3_79vb_aQITZQI1QQI2QQInNQIDSgETRgE1NgEjRgE4QwEkUwEHJwEmUwECWAFWNQFkJhAWNxACVxAkJxAoQBBFOyABSyAYUCBoNSBhNDBWITBGK9-7_39_uv9-_9_3_79vb_RQI1QQI2NQIDSgEXNgEjRgE4QwE0JwEmUwECWxACVxAoQBBFOyAUZyABSyAYUCBoNTBGK9-__39_uv9-_9_3_79vb_WQI1QQI2NQIDSgE1QgEXNgEjRgE4QwECVwE0JwEmUwECWQFGJhATRxAoQBBFORBiRCBoVSBWQTBGSUBxYUBBKUBYM9-7__9_uv9-_9_3_79vb_RQI1QQI2NQIDSgEXNgEjRgE4QwE0JwEmUwECWxACVxAoQBBFOyAUZyABSyAYUCBoNTBGK9-___9_uv9-_9_3_79vb_UQI1QQI2NQIDSgE1QgEXNgEjRgE4QwECVwE0JwEmUwECWhATRxAoQBBFOCBoVTBGSUBSYUBxYUBBKUBYM9-_f39_uv9__9_3_79vb_aQITZQI1QQI2QQInNQIDSgETRgE1NgEjRgE4QwEkUwEHJwEmUwECWAFWNQFkJhAWNxACVxAkJxAoQBBFOyABSyAYUCBoNSBhNDBWITBGK9-7_39_uv9__9_3_79vb_RQI1QQI2NQIDSgEXNgEjRgE4QwE0JwEmUwECWxACVxAoQBBFOyAUZyABSyAYUCBoNTBGK9-__39_uv9__9_3_79vb_WQI1QQI2NQIDSgE1QgEXNgEjRgE4QwECVwE0JwEmUwECWQFGJhATRxAoQBBFORBiRCBoVSBWQTBGSUBxYUBBKUBYM9-7__9_uv9__9_3_79vb_RQI1QQI2NQIDSgEXNgEjRgE4QwE0JwEmUwECWxACVxAoQBBFOyAUZyABSyAYUCBoNTBGK9-___9_uv9__9_3_79vb_UQI1QQI2NQIDSgE1QgEXNgEjRgE4QwECVwE0JwEmUwECWhATRxAoQBBFOCBoVTBGSUBSYUBxYUBBKUBYM9-7__9_uvf__-_3-3-vb_RQITZQI1QQI3QQIDSgETRgE1NgE4UwEHJQFkJxA2RBBXNBBFOyAUgyARhyAFZSBoNDFGK9-b_39_v__37_u_7f27f_QQIzRwFChAGlchMYdhQFexAoUBCSNCB1ECBThCG3UCG0VDBBKDCUUDGSRDKUdHCFN9-7____t__9Ojb--327f_nQITZQI1cQI1cQITRQITRgE1ggE1QgE1QgE1NgEXZwEChwEChAFThAFThAFjhQFnQQFnQgF0JxAChxA0JxAmUxA0ZhBXNyAFFyAFZyAUhyAHGyA4RyA4RCBTdCBTdCB1gCB1gCB2gSBoNDBoFUBHKUBHKkBDK9-7____t__9Ojb--327f_nQITZQI1cQI1cQITRQITRgE1ggE1QgE1QgE1NgEXZwEChwEChAFThAFThAFjhQFnQQFnQgF0JxAChxA0JxAmUxA0ZhBXNyAFFyAFZyAUhyAHGyA4RyA4RCBTdCBTdCB1gCB1gCB2gSBoNDBoFUBHKUBHKkBDKdHv__-_9-7_-f_-7v37f_KQI3QQI4NQIDSwE1RAF3UAFDWxAYRDBVgDBxVUBHOdHv__-_9_7_-f_-7v37f_WQIjhQI3QQI4NQIDSQI4UgEjVgE2hwElYwEEWwEIdAF3UAFDWQFoNgFFKwFyghAGOxAYJxAYRyAlFDBVgDBxVUBHOdHv__-_9-7_-f__7v37f_VQI2cQI3QQIzVQIDSgEnNwE1JwE1RAF3UAFDWhA2UhAodxASZxA0hxAHVRB2NhBXJxBjgyAlFDBVgDBxVUBHOdHv__-_9_7_-f__7v37f_dQI2cQIjhQI3QQIzVQIHOQIDSQI4UgEjVgE2hwElYwEEWwEIdAF3UAFDWQFoNgFFKwFyghA2UhAodxASZxA0hxAHVRB2NhBXJxBjgyAlFDBVgDBxVUBHOdHv__-_9-7_-f_-7v_7f_OQI3QQIDSgE2NwEXJwE1RAF3UAFDWhAoNxAFKxAYRyAWFDBVgDBxVUBHOdHv__-_9_7_-f_-7v_7f_YQI2cQIzRQI3UQI4QQIDWQIDWgE2UwESZwEIVAFjVAFzVAF4UQFGOgFnUhAoNxAFKxA0VBB2URBnNRBDayAWFUB4ZlBBhlBXQdHv__-_9-7_-f__7v_7f_YQIjhQIzRQI3UQI3UQI4QQIDWgE2NwEXJwEIVAFjVAFzVAF4UQFGOQF3YhAjVxAlYxA0VBB2URBnNhBCWyAWFUB4ZlBBhlBXQdHv__-_9_7_-f__7v_7f_YQI2cQIjhQIzRQI3UQI4QQIDWgE2UwESZwEIVAFjVAFzVAF4UQFGOgFnUhAjVxAlYxA0VBB2URBnNhBCWyAWFUB4ZlBBhlBXQ9-b_39_v__37_u_7f2_f_SQITRQI2QQI4NgEjRgE3QwEkUwEiRwEmUwEyVAFWNhAFOxAIJyAUYyARZyAUFyAFdCBnNTB2J"
theorem badCases5_ok : badCases5.all Impossible.ok = true := by decide +kernel
def badCases6 : List Impossible := records 2 "9-bf_9_e__37_-_v12_f_gQI1cQITRQI2QQI4NQIDSgEjdgE2QwEkUwE0JwEiRAFWNhA1QhA1hhAjRhAXZxACVxAGJxAIdBBDWRBnQxBygyAVYyAUFyAUhCBTdCB1gSBGGSBoNiB0FDBhcUB4FUBHK9-7____t__8Ojb--32_f_YQITZQI1cQI2QQIzRgE1ggE1QgEjRgEXZwEChAFThQFnQgF0JxACVxAmUxA0ZBB1gBBzVhBXNyAFZyAUhSBoNDBoFDBGKUBHG9-7____t__9Ojb--32_f_VAF3gQJodwNGhxA0hxBThxJDVSBGSDBoVjBEezFFSzFoQUJGO0BTI0NFaEC1EEC2c1BhRFCHNFG0N2B4QGCDddHv__-_9-7_-f_-7v3_f_KQI3QQI4NQIDSwE1RAF3UAFDWxAYRDBVgDBxVUBHOdHv__-_9_7_-f_-7v3_f_WQIjhQI3QQI4NQIDSQI4UgEjVgE2hwElYwEEWwEIdAF3UAFDWQFoNgFFKwFyghAGOxAYJxAYRyAlFDBVgDBxVUBHOVHv7_-v9_71-W9_7v3_f_eQIHWQF3IQFGKQJ2QwFkUwJDSAKXRhAoNxQldBJ2VRBnJRBzRRJnRhBCNxNlRyA1RyEIVCFnNDFCaDFYdTBmgUB4EkBBe0BTg0BFG0FFOECWNECXFEOXZlB0gVHv7_-v9_71_W9_7v3_f_TQIjhQIjRQI2UQI2UQI4QQIDWwESZwEoUAFzVAF4UQFGOhAjVxAkYBB3YhBCWyAWFUB4ZkBVclBBhdHv__-_9-7_-f__7v3_f_VQI2cQI3QQIzVQIDSgEnNwE1JwE1RAF3UAFDWhA2UhAodxASZxA0hxAHVRB2NhBXJxBjgyAlFDBVgDBxVUBHOdHv__-_9_7_-f__7v3_f_dQI2cQIjhQI3QQIzVQIHOQIDSQI4UgEjVgE2hwElYwEEWwEIdAF3UAFDWQFoNgFFKwFyghA2UhAodxASZxA0hxAHVRB2NhBXJxBjgyAlFDBVgDBxVUBHO9-ff__7u_9_b_Z-_--_f_YQITRQI2QQI3QQIDSgETRgEjVgE4QwEkUwEkgwEHJwEiRwEmUwEyVAFGOAF3UQFChhAzVyAXUyAEWCB4USBBdSBoNTB2JUBHKdHv__-_9-7_-f_-7v__f_OQI3QQIDSgE2NwEXJwE1RAF3UAFDWhAoNxAFKxAYRyAWFDBVgDBxVUBHOdHv__-_9_7_-f_-7v__f_YQI2cQIzRQI3UQI4QQIDWQIDWgE2UwESZwEIVAFjVAFzVAF4UQFGOgFnUhAoNxAFKxA0VBB2URBnNRBDayAWFUB4ZlBBhlBXQVHv7_-v9-71-W9_7v__f_TQIjhQIjRQI2UQI2UQI4QQIDWwESZwEoUAFzVAF4UQFGOhAjVxAkYBB3YhBCWyAWFUB4ZkBVclBBhVHv7_-v9_71-W9_7v__f_TQIjhQIjRQI2UQI2UQI4QQIDWwESZwEoUAFzVAF4UQFGOhAjVxAkYBB3YhBCWyAWFUB4ZkBVclBBhVHv7_-v9-71_W9_7v__f_TQIjhQIjRQI2UQI2UQI4QQIDWwESZwEoUAFzVAF4UQFGOhAjVxAkYBB3YhBCWyAWFUB4ZkBVclBBhVHv7_-v9_71_W9_7v__f_TQIjhQIjRQI2UQI2UQI4QQIDWwESZwEoUAFzVAF4UQFGOhAjVxAkYBB3YhBCWyAWFUB4ZkBVclBBhdHv__-_9-7_-f__7v__f_YQIjhQIzRQI3UQI3UQI4QQIDWgE2NwEXJwEIVAFjVAFzVAF4UQFGOQF3YhAjVxAlYxA0VBB2URBnNhBCWyAWFUB4ZlBBhlBXQdHv__-_9_7_-f__7v__f_YQI2cQIjhQIzRQI3UQI4QQIDWgE2UwESZwEIVAFjVAFzVAF4UQFGOgFnUhAjVxAlYxA0VBB2URBnNhBCWyAWFUB4ZlBBhlBXQdHt__7_9o2_7891fdz7n_IQI2QQI4NQIDShAnNxACZxA0JxAoQBBGO9-_f39_uv9-_-_7_u7fv_bQITZQI1QQI2QQInNQInNQIDSgETRgE1NgEzRgE4QwEHJwEnUwEoQwECWAFWNAFFOQFkJhAWNxAkJyABhyAVgyAnRyA2VCB4NSBhNDBWITBHK9-_f39_uv9__-_7_u7fv_aQITdQI1QQI2NQI3QQIDSgEXNgEzRgE4QwECVwE0JwEnUwEoQwECWAFFOhATRhAlNxAkUxAGJBBXNRB0JyABhyAVgCB4NSBxcDBScTBHK9-b___7_39v9--_Vf_fv_hQITRQI3QgE2cgE1QgEjRgEjVwEkUwEiRwEnUwECWAFXNhAzVxAIJxAIJxAmUxAyRxAEahBFKhBYNyAUYyAUgyARZyAVgyAxRCB1YCBHOCB4ZSBnFSB2NiBBhiBXRDBnFTBHK9-b___7_39v9-__Vf_fv_jQITRQI3QgE2cgE1QgEjRgEjVwEoUwECeAFXNhAzVxAmUhBFKhBYNyAUYyAUgyARZyARhyAFFyAFFyAxRyAxRyAXUyAXUCB1YCBHOCB4ZSBnFSB2NiBBhiBXRDBSdDBnhTB4JjBUgzBFS9-b___7_39v9-v_V9_fv_eQITdQI1QgETRgE2UgEzRgE4QwECVwEmQwEoUwECeQF0JhAFOhAFOhAjRhA3UhAYZxAnQhBEKhBINyABhyARhyAXUCB4NSB2FDBSdDB2FDBnhTB4JjBUgzBFS9-b___7_39v9-__V9_fv_agMUZwFDZwF1YwFUNhJEOyAFZCB2EiBXNyNWRyNWRyNlhDBSFTB0FjBHhjF0hjJHhzBFGzBYJzBkVzFGKkBzh0JWh1JDZ1J4Q2BlQGGyc9-b___7_39v9-_3V__fv_nQI1cQI2QQI2QQInNgE2UgEzRwECVwECVwEidwEiRwEmUAF1NAFXhQFHJgFkcgFkchATRyABZyAUgyAVYyARhyAXQCBTZCBTZCB1gSBnNiB1RiB1RDBSZDB2hTB4JTBHajBBhjBVgjB0VUBBKkB3IkB3I0BoM9-ff3_7u_9__-_7V__fv_SQI1QQInNQIDSgEzRgE4QwECVwEnUwEoQwECWAFFOhAWNxAkJyABhyAVgyAXQyAxVCB4NTBHK9-f---_Pb9-phv_L_b_y_PQInNgETRgE1NgE2QwEiRwEnUyA1RCBThCB2UDBiVDBHKDB4VTBnQUBoJUBGO9-f---_Pb9-pi3_V_r_0_PQInNgETRgE1NgE2QwEiRwEnUyA1RCBThCB2UDBiVDBHKDB4VTBnQUBoJUBGO9-f---_Pb9-pj__f_7_2_PQInNgETRgE1NgE2QwEiRwEnUyA1RCBThCB2UDBiVDBHKDB4VTBnQUBoJUBGOZHvN__1__-3_5f_9f3n3_XQIjVQI4NQI4UgEjVgEGOgE3YwElQwEYJwEYJwEyRhADaxAlYxACWRBoNyAUcyARdyAYUCB2USBHOSB4ZiBRhiBHVDB1JZHvN__3__-3_5f_9f3n3_UQIjVQI4NQI4UgEjVgEGewElQwEYJwEYdwFyghADaxAlYxACWRBoNyAYUCB2USBHOSB4ZiBRhiBHVTB0JZHvN__3__-3_6_-7v3n3_YQIjVQI4NQI4UgE2QgEDawElYwECWQFoNhAjRhAjVhAGexAlQxAYJxAYdxBygyAVgCB2USBHOSB4ZiB0FiBHViBBWTBHFTB0JVHv7_-v__2f_W9-__z_3_NQI2cQIjVQIHOgE2UgEzVgE4UgFXJxAFKyARhyAWFyAldSB4NiBXMVHv7_-v9_71_W9-_t3_3_MQIjRQI4QgE2NgE3UgEDehAzVxAkYxAHhBBoNxBygyAWFyBFGVHv7_-v9_71-W9__t3_3_MQIjRQI4QgE2NgE3UgEDehAzVxAkYxAHhBBoNxBygyAWFyBFGVHv7_-v9_71_W9__t3_3_MQIjRQI4QgE2NgE3UgEDehAzVxAkYxAHhBBoNxBygyAWFyBFGVHv7_-v9-71_W9-_93_3_MQIjRQI4QgE2NgE3UgEDehAzVxAkYxAHhBBoNxBygyAWFyBFGVHv7_-v9_71_W9-_93_3_MQIjRQI4QgE2NgE3UgEDehAzVxAkYxAHhBBoNxBygyAWFyBFGVHv7_-v9-71-W9__93_3_MQIjRQI4QgE2NgE3UgEDehAzVxAkYxAHhBBoNxBygyAWFyBFGVHv7_-v9_71-W9__93_3_MQIjRQI4QgE2NgE3UgEDehAzVxAkYxAHhBBoNxBygyAWFyBFGVHv7_-v9-71_W9__93_3_MQIjRQI4QgE2NgE3UgEDehAzVxAkYxAHhBBoNxBygyAWFyBFGVHv7_-v9_71_W9__93_3_MQIjRQI4QgE2NgE3UgEDehAzVxAkYxAHhBBoNxBygyAWFyBFG98ueN__42ar_8V9L_7b6_OQITdQI1gQIjRQI3QgE2NwEkYwEHJwECSAF1YAFThBBjVBB3URB4RUBGG9-f___7u_937f_v_t_26_RAFHWgFEegFYdBBodRBHaCBXFCBFGyBGh0BVg0FihECSFlBxh1BYI1FmgFCxR2BkM2J4Q9-f___7u_9_7f_v_t_26_ZQITZQI1ggEjhgE2UgE2UwECVwEHJwEEKwEmUwEyVAFDWQFoJgFYJhAzVhA3YBBoVRBHKRB4ZhBlchBEWyARZyAXUSBIFTB2JUBCG9-f___7u_937f_v_9_26_YQI1YQI2NQI2NQInhgEXNgEXNgE1hwECVwEmUwEyVAFDWwF4IhAzVhA3YBBoVRBHKRB4ZhBlchBEWyARZyAXUSBIFTB2JUBCG9-f___7u_9_7f_v_9_26_YQI1YQI2NQI2NQInhgEXNgEXNgE1hwECVwEmUwEyVAFDWwF4IhAzVhA3YBBoVRBHKRB4ZhBlchBEWyARZyAXUSBIFTB2JUBCG"
theorem badCases6_ok : badCases6.all Impossible.ok = true := by decide +kernel
def badCases7 : List Impossible := records 2 "98-_n__9e7__8V9e_7z7_kQI1YQI1cQIThQIThQI2QQIGOQI3QQIDSQIDSQIodgETZgE1QgEjRgEzRgE4QgE4YwEoQAFHOAFHagFkggFyRhA4UhADexACVxA0JBBzVRBmQRBHKRBHSxBYJCB1NCB4USBhRDBXIUBoFUBGKdHt_-799t-_9d_3_d7f9_SQI2QQIzVQIDSQI4UgEjVgE3UwEnUwEEWQF4NxACZxA0JxAoQBBGOyARdyAkFyAGVSBnNDBVIVHt7_6v9t-_vhDj7nf_9_IwEkYwEChwEFKxACZxAUJxAoQyAlFDBGGdHt_-799t-_9d_3_d7_9_SQI2QQIzVQIDSQI4UgEjVgE3UwEnUwEEWQF4NxACZxA0JxAoQBBGOyARdyAkFyAGVSBnNDBVI9-f___7u_937f_v_t_2-_bQIjRQI2NQI2NQI4QgEXNgEjRgEjRgE3QgE3QgEDSwE0JwEmQwEmUwEyVAF4YhA2QhAzVyAUYyARZyAxRyAXUCBnNCBnVCBFaSBBdTB2JkBYI9-f___7u_9_7f_v_t_2-_SQInNQI3QQIDSgE1NgEzRgE4QwEiVwEnUhA3UhAzZBBGehBCdyAVYyAxVCBYdSBUcTBnJ0Bhg9-f___7u_93bebuV9_2-_ZQIjRQI2NQI2NQI4YgEXNgEjRgE3QgE3QgEDSwE0JwEmUwEyVhA2QhAzVhBIJyAUYyARZyAxRyAXUCBnNCBnVCBFaSBBdiBUgTB2J9-f___7u_9_bebuV9_2-_SQInNQI3QQIDSgE1NgEzRgE4QwEiVwEnUhA3UhAzZBBGehBCdyAVYyAxVCBYdSBUcTBnJ0Bhg9-f___7u_937f_v_9_2-_bQIjRQI2NQI2NQI4QgEXNgEjRgEjRgE3QgE3QgEDSwE0JwEmQwEmUwEyVAF4YhA2QhAzVyAUYyARZyAxRyAXUCBnNCBnVCBFaSBBdTB2JkBYI9-f___7u_9_7f_v_9_2-_SQInNQI3QQIDSgE1NgEzRgE4QwEiVwEnUhA3UhAzZBBGehBCdyAVYyAxVCBYdSBUcTBnJ0BhgdHt_-799t-_9f_1_dzf__VQIjRQI4QgEzhgE2UgE3QgE3QgEzVgEDShAzRxAkYxAHhBBoNxBygyABdyAVcyAGFyAYRyAkVCBHOSB2NyBEGdHt_-799t-_9__1_dzf__VQIjRQI4QgEzhgE2UgE3QgE3QgEzVgEDShAzRxAkYxAHhBBoNxBygyABdyAVcyAGFyAYRyAkVCBHOSB2NyBEGdHv_-_9__-_9_-97_zf__bQI2QQIHOQIDSgEzVgE3YwECZAF2UAFDWhA2UhAoNhAodxAEexBjgyABdyAVcyAGFyAFGyAYRyAkVSB2NiBXFDB1FDBXJDBiVDBBKDBYUUBGOdHv_-_9__-_9f_97_zf__QgE4QAFDeAJ4cxACZBCmcBCkdiN4RyNWhjFCh0Jlh1JDhFCjYFCycGGFJGGUNHGkYdHv_-_9__-_9__97_zf__YQI2QQI3QQIDSgE3ggEjVgEzRgEzRgE3UgE4QwECZAF2UAFDWwFkgyAUcyARdyAFSyAGVCB4NSBnNDBXJDB1hDBiVUBGO0BoMdHv_-_9__-_9_-9__zf__egE2VgQGWwFShAGFdBBjVBB4UBJ4VRBHShB0NhBnMyEYZyEFeCBjhCB4UCFHWSB2ESFGSCCTFTBCGTJHZjFkgDClEUNodkFYJEGlNEKTdlByhlJ4c1BmQHCCNdHv_-_9__-_9f_9__zf__aQI2QQIHOQIDSgEjVgEzRgEzRgE3UgE4QgE4QwECZwEEKwEnQAF2UAFDWyAUcyARdyAFSyAGVCB4NCB4NSBnNDBhgDBVgDBXJDBiVUBGOdHv_-_9__-_9__9__zf__YQI2QQI3QQIDSgE3ggEjVgEzRgEzRgE3UgE4QwECZAF2UAFDWwFkgyAUcyARdyAFSyAGVCB4NSBnNDBXJDB1hDBiVUBGO0BoMJHNFv7X9tmz_o81Vdzj__IQI2UQI4NQIDWhAnNxASZxA1JxAoURBGORHuJ_9n-261_Q95fuzj__IQI2UQI4NQIDWgEnNwESZwE1JwEoUQFGOZHvN__3_-7_-499fv3j__IQI2UQI4NQIDWgEnNwESZwE1JwEoUQFGOZHvN__1_9_X_5__9_zn__VQI2UQI2UQIzVQIzVQIHOgEjVgE3YwESZwElQwEnUwECSAJjhAJ2UQF2NhA4YxASZRBzZiBUgiBHVkBFKlBhcZHvN__1__-3_5f_9f3n__KQIjVQI4UhADaxAlYRBoNCB2hiBBhDBXhTBUg0BygZHvN__3__-3_5f_9f3n__KQIjVQI4UhADaxAlYRBoNCB2hiBBhDBXhTBUg0BygZHvN__3__-3_6_-7v3n__OQIjVQI4UgE2QgEDawElYwESRQFoNhAjRxAlQCB2hiBBSDBXhTBYQ0Byg9-ff3_7u_9__9_3_7d5__SQI1QQI2NQIDSgEXNgEjRgE4QwE0JwEmUwECWxACVxAoQBBFOyAUYyARZyABSyAYUCBoNTBGK9-f_3_7u_9__9_3_7d5__SQI1QQI2NQIDSgEXNgEjRgE4QwE0JwEmUwECWxACVxAoQBBFOyAUYyARZyABSyAYUCBoNTBGKdHt__7_9t2__891fdz7__IQI2QQI4NQIDShAnNxACZxA0JxAoQBBGO9-b_39_v__37_u_7f27__SQITRQI2QQI4NgEjRgE3QwEkUwEiRwEmUwEyVAFWNhAFOxAIJyAUYyARZyAUFyAFdCBnNTB2J9-b_39_v__37_u_7f2___SQITRQI2QQI4NgEjRgE3QwEkUwEiRwEmUwEyVAFWNhAFOxAIJyAUYyARZyAUFyAFdCBnNTB2J"
theorem badCases7_ok : badCases7.all Impossible.ok = true := by decide +kernel
def badCases : List Impossible := [badCases0, badCases1, badCases2, badCases3, badCases4, badCases5, badCases6, badCases7].flatten
theorem badCases_ok : badCases.all Impossible.ok = true := by
  simp only [badCases, List.flatten_cons, List.flatten_nil, List.all_append, badCases0_ok, badCases1_ok, badCases2_ok, badCases3_ok, badCases4_ok, badCases5_ok, badCases6_ok, badCases7_ok, List.all_nil, Bool.and_self]
theorem badCases_sound (z : Impossible) (hz : z ∈ badCases) : z.claim :=
  Impossible.sound z (List.all_eq_true.mp badCases_ok z hz)
end Ququart.Algebra

/- Extension -/
namespace Ququart.Coverage
open Ququart.Local Ququart.Algebra Matrix
noncomputable section



def axis (r : Ref 8) (p : Fin 8 ≃ Slot) : Trip := ![p r.a, p r.b, p r.c]
def other (r : Ref 8) (p : Fin 8 ≃ Slot) : Trip := ![p r.d, p r.e, p r.f]
def expand (r : Ref 8) : Ref 9 :=
  ⟨r.a.castSucc,r.b.castSucc,r.c.castSucc,r.d.castSucc,r.e.castSucc,r.f.castSucc,r.u.castSucc⟩
def append (v : Fin 8 → Vec) (w : Vec) : Fin 9 → Vec := Fin.lastCases w v
def label (i : Fin 8) := decide (i.val ≥ 4)
def respects (p : Fin 8 ≃ Slot) (flip : Bool) :=
  ∀ i, (p i).1 = (flip ^^ label i)

lemma bracket4 (c : Chart) (a b d : Slot) (v : Vec) :
    bracket c ![a,b,d] v = vol v (c a) (c b) (c d) := by
  unfold bracket vol rows4
  congr 1
  ext i j
  fin_cases i <;> rfl

lemma flip_signed (f x y : Bool) (a b d e : ℂ)
    (h : sign x * a * b = sign y * d * e) :
    sign (f ^^ x) * a * b = sign (f ^^ y) * d * e := by
  cases f <;> cases x <;> cases y <;> simp [sign] at h ⊢ <;> first | exact h | linear_combination -h

lemma old_hits (c : Chart) (p : Fin 8 ≃ Slot) (r : Ref 8) (i : Fin 8) :
    crosses c (axis r p) (other r p) (c (p i)) ↔ r.hit (c ∘ p) i := by
  unfold crosses axis other
  rw [bracket4, bracket4]
  rfl

lemma old_agree (c : Chart) (p : Fin 8 ≃ Slot) (r : Ref 8) (i : Fin 8) (f : Bool)
    (hf : respects p f) (h : r.agree (c ∘ p) i (label i)) :
    aligned c (axis r p) (other r p) (p r.u) (p i).1 (c (p i)) := by
  unfold aligned axis other
  rw [hf i, hf r.u, bracket4, bracket4, bracket4, bracket4]
  apply flip_signed
  exact h

lemma extra_agree (c : Chart) (p : Fin 8 ≃ Slot) (r : Ref 8) (f y : Bool) (w : Vec)
    (hf : respects p f) (h : (expand r).agree (append (c ∘ p) w) 8 (f ^^ y)) :
    aligned c (axis r p) (other r p) (p r.u) y w := by
  unfold aligned axis other
  rw [hf r.u, bracket4, bracket4, bracket4, bracket4]
  have hh := flip_signed f _ _ _ _ _ _ h
  simp only [Ref.h,Ref.g,expand,Q.val,append,show (8 : Fin 9) = Fin.last 8 from rfl,
    Fin.lastCases_last, Fin.lastCases_castSucc, Function.comp_apply, Fin.val_castSucc] at hh
  rw [← Bool.xor_assoc, Bool.xor_self, Bool.false_xor] at hh
  exact hh


end
abbrev J := Fin 9
def ren9 (g : I → J) (q : Q 8) : Q 9 := ⟨g q.a,g q.b,g q.c,g q.d⟩
lemma nz_ren9 (v : J → Vec) (g : I → J) (q : Q 8) :
    nz (v ∘ g) q.mask ↔ nz v (ren9 g q).mask := by
  rw [nz_iff,nz_iff]
  rfl
def target9 (qs : List (Q 8)) (s : State) (g : I → J) (m : ℕ) :=
  ((m &&& univ qs) == m) && qs.all (fun q =>
    if m.testBit q.mask then s.y.testBit (ren9 g q).mask else s.n.testBit (ren9 g q).mask)

theorem target9_sound {v : J → Vec} {s : State} (h : models (nz v) s)
    {l : List (Q 8)} (hl : spansAll l) (g : I → J) (m : ℕ)
    (ok : target9 l s g m = true) : realizes m (v ∘ g) := by
  rw [target9,Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at ok
  intro q
  rw [← nz_iff]
  unfold on
  by_cases hq : (univ l).testBit q.mask = true
  · obtain ⟨w,hw,he⟩ := (univ_mem l _).mp hq
    rw [← he,nz_ren9]
    have hr := ok.2 w hw
    split at hr
    · rename_i ha
      exact iff_of_true ha (h.1 _ hr)
    · rename_i ha
      exact iff_of_false ha (h.2 _ hr)
  · apply iff_of_false
    · intro hy
      rw [← ok.1,Nat.testBit_and,Bool.and_eq_true] at hy
      exact hq hy.2
    · intro hy
      exact hq (hl _ _ _ _ (nz_distinct _ _ hy))

def distinctQ9 (q : Q 9) := q.a != q.b && q.a != q.c && q.a != q.d &&
  q.b != q.c && q.b != q.d && q.c != q.d

lemma nz_distinct9 (v : J → Vec) (q : Q 9) (h : nz v q.mask) : distinctQ9 q = true := by
  rw [nz_iff, val_word,← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det,
    ← Matrix.linearIndependent_rows_iff_isUnit] at h
  have inj : Function.Injective (word q) := Function.Injective.of_comp
    (show Function.Injective (v ∘ word q) from h.injective)
  have hn : ∀ i j, i ≠ j → word q i ≠ word q j := fun _ _ h => mt (@inj _ _) h
  simp only [distinctQ9, Bool.and_eq_true, bne_iff_ne]
  exact ⟨⟨⟨⟨⟨hn 0 1 (by decide),hn 0 2 (by decide)⟩,hn 0 3 (by decide)⟩,
    hn 1 2 (by decide)⟩,hn 1 3 (by decide)⟩,hn 2 3 (by decide)⟩


def all9 : ℕ := 0x1000101160001011601161668000101160116166801161668166868800001011601161668011616681668688001161668166868801668688068808000
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

lemma spans9 : ∀ a b c d : J, distinctQ9 ⟨a,b,c,d⟩ = true →
    all9.testBit (Q.mask (n:=9) ⟨a,b,c,d⟩) = true := by decide +kernel

def exact9 (s : State) (m : ℕ) := (s.y == m) && (s.y ||| s.n == all9)
lemma exact9_sound {v : J → Vec} {s : State} (h : models (nz v) s)
    {m : ℕ} (ok : exact9 s m = true) : realizes m v := by
  rw [exact9,Bool.and_eq_true,beq_iff_eq,beq_iff_eq] at ok
  intro q
  rw [← nz_iff,← ok.1]
  constructor
  · exact h.1 _
  · intro hn
    have he := spans9 _ _ _ _ (nz_distinct9 v q hn)
    rw [← ok.2,Nat.testBit_or,Bool.or_eq_true] at he
    exact he.resolve_right (fun hq => h.2 _ hq hn)

def emb (y : Bool) (k : D) (i : I) : J := if i = pos y k then 8 else i.castSucc
def basis9 (y : Bool) (k : D) := quad (emb y k ∘ pos y)
def pv (v : J → Vec) (y : Bool) (k : D) := nz v (basis9 y k).mask
def pairPv (v : J → Vec) (y : Bool) := ∃ i j, i ≠ j ∧ pv v y i ∧ pv v y j

def root9 (z : Old) : State :=
  ⟨z.mask ||| 2^((expand z.ref).h 8).mask ||| 2^((expand z.ref).g 8).mask, univ full ^^^ z.mask⟩

lemma root_sound {v : I → Vec} {w : Vec} {z : Old} (hv : realizes z.mask v)
    (hh : (expand z.ref).hit (append v w) 8)
    (hu : z.mask &&& univ full = z.mask) : models (nz (append v w)) (root9 z) := by
  have eq : ∀ q : Q 8, nz (append v w) q.mask ↔ z.mask.testBit q.mask = true := by
    intro q
    have he : append v w ∘ Fin.castSucc = v := by
      funext i
      simp [append]
    have hz := nz_ren9 (append v w) Fin.castSucc q
    rw [he,nz_iff,← hv q] at hz
    exact hz.symm
  constructor
  · intro i hi
    simp only [root9,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at hi
    rcases hi with (hi|rfl)|rfl
    · have hi' := hi
      rw [← hu,Nat.testBit_and,Bool.and_eq_true] at hi'
      obtain ⟨q,_,rfl⟩ := (univ_mem _ _).mp hi'.2
      exact (eq q).mpr hi
    · exact (nz_iff _ _).mpr hh.1
    · exact (nz_iff _ _).mpr hh.2
  · intro i hi hn
    simp only [root9,Nat.testBit_xor] at hi
    have hf : (univ full).testBit i = true := by
      by_contra h
      have hz : z.mask.testBit i ≠ true := by
        intro ht
        rw [← hu,Nat.testBit_and,Bool.and_eq_true] at ht
        exact h ht.2
      simp [Bool.eq_false_iff.mpr h,Bool.eq_false_iff.mpr hz] at hi
    obtain ⟨q,_,rfl⟩ := (univ_mem _ _).mp hf
    rw [hf,(eq q).mp hn] at hi
    contradiction
end Ququart.Coverage

/- Verify9 -/

namespace Ququart.Coverage
open Ququart.Local Ququart.Algebra
set_option maxRecDepth 20000
set_option maxHeartbeats 5000000

def levels : List ℕ := [1,4,2,3,4,1,3,4,1,5,1,3,3,2,2,1,1,2,3,2,1,1,1,1,1,5,3,3,4,1,2,3,3,2,1,1,1,3,2,1,2,1,2,3,2,1,2,2,1,2,2,1,1,1,1,1,2,1,1,3,4,1,2,1,1,2,3,1,1,1,1,2,1,1,2,1,1,2,1,1,1,1,1,1,1,3,2,1,1,1,6,3,3,1,6,5,4,4,2,1,1,3,4,3,4,1,2,1,1,1,1,3,1,1,1,1,2,4,1,1,1,1,2,1,1,3,1,2,1,1,3,2,1,1,1,1,3,5,1,1,3,4,4,4,3,3,3,2,3,1,2,2,2,2,2,2,3,1,2,1,2,4,1,2,3,2,2,2,1,1,2,2,1,2,3,1,1,1,1,1,1,4,3,2,1,3,2,2,2,1,2,1,1,1,1,1,2,1,1,1,1,2,2,1,1,1,1,1,2,2,1,1,1,2,1,2,2,1,1,2,1,1,1,2,1,1,2,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,3,2,3,1,2,2,1,3,2,2,1,1,1,1,1,1,1,1,1,1,1,3,2,3,2,1,1,1,1,3,3,1,2,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def ranked := oldCases.zip levels
def targets9 := (data.map fun t => (t.1,0)) ++ (ranked.map fun t => (t.1.mask,t.2))

lemma ranked_eq : ranked.map Prod.fst = oldCases := by
  rw [ranked,List.map_fst_zip]
  rw [old_length]
  decide +kernel

def lower (v : I → Vec) (d : ℕ) : Prop :=
  ∃ g f, blockPerm g f ∧ ∃ z ∈ targets9, z.2 < d ∧ realizes z.1 (v ∘ g)
def outcome (v : J → Vec) (r : Ref 8) (d : ℕ) (y : Bool) : Prop :=
  (expand r).agree v 8 y ∨
    ∃ k, pv v y k ∧ (successful (v ∘ emb y k) ∨ lower (v ∘ emb y k) d)
def lowTest (s : State) (y : Bool) (k : D) (d p : ℕ) :=
  permOK p && (targets9[p >>> 17]?).any fun z =>
    decide (z.2 < d) && target9 full s (emb y k ∘ perm p) z.1
lemma lowTest_sound {v : J → Vec} {s : State} (hs : models (nz v) s)
    {y : Bool} {k : D} {d p : ℕ} (h : lowTest s y k d p = true) :
    lower (v ∘ emb y k) d := by
  rw [lowTest,Bool.and_eq_true] at h
  refine ⟨_,_,perm_sound _ h.1,?_⟩
  have ht := h.2
  cases he : targets9[p >>> 17]? with
  | none => simp [he] at ht
  | some z =>
    simp only [he,Option.any_some,Bool.and_eq_true,decide_eq_true_eq] at ht
    exact ⟨z,List.mem_of_getElem? he,ht.1,target9_sound hs full_spans _ _ ht.2⟩

def shortage (s : State) (y : Bool) (k : D) :=
  (List.finRange 4).all fun i => i == k || s.n.testBit (basis9 y i).mask

lemma shortage_sound {v : J → Vec} {s : State} (hs : models (nz v) s)
    {y : Bool} {k : D} (ht : pairPv v y) (h : shortage s y k = true) : False := by
  obtain ⟨i,j,hn,hi,hj⟩ := ht
  have eq : ∀ t, pv v y t → t = k := by
    intro t hp
    have hq := List.all_eq_true.mp h t (List.mem_finRange t)
    rw [Bool.or_eq_true,beq_iff_eq] at hq
    exact hq.resolve_right (fun hh => hs.2 _ hh hp)
  exact hn ((eq i hi).trans (eq j hj).symm)

def cut9 (s : State) (y : Bool) (k : D) (π : D → D) :=
  choices.all fun sel => s.y.testBit (quad (emb y k ∘ transversal π sel)).mask

lemma cut9_sound {v : J → Vec} {s : State} (hs : models (nz v) s)
    {y : Bool} {k : D} {π : D → D} (h : cut9 s y k π = true) :
    successful (v ∘ emb y k) := by
  refine ⟨π,?_⟩
  intro sel
  rw [nz_ren9]
  exact hs.1 _ (List.all_eq_true.mp h _ (all_choices sel))

def same (a b : Ref 9) := a.a == b.a && a.b == b.b && a.c == b.c &&
  a.d == b.d && a.e == b.e && a.f == b.f && a.u == b.u
lemma same_sound (a b : Ref 9) (h : same a b = true) : a = b := by
  cases a
  cases b
  simp only [same,Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩ := h
  rfl

def read4 (x j : ℕ) : J := ⟨(x >>> (4*j)) % 16 % 9,Nat.mod_lt _ (by decide)⟩
def gp9 (x : ℕ) : Step 9 :=
  ⟨read4 x 0,read4 x 1,read4 x 2,read4 x 3,read4 x 4,read4 x 5⟩

def leaf9 (r : Ref 8) (d : ℕ) (y : Bool) (s : State) (t : ℕ) : Bool :=
  let tag := t % 8
  let p := t >>> 3
  let k := digit p 0
  if tag = 0 then gpCheck s (gp9 p)
  else if tag = 1 then shortage s y k
  else if tag = 2 then s.y.testBit (basis9 y k).mask &&
    cut9 s y k (fun i => digit p (i.val+1))
  else if tag = 3 then s.y.testBit (basis9 y k).mask && lowTest s y k d (p >>> 2)
  else if tag = 4 then (badCases[p]?).any (fun t => exact9 s t.mask)
  else (moreCases[p]?).any (fun t => same t.ref (expand r) && t.side == y && exact9 s t.mask)

lemma leaf9_sound {v : J → Vec} {r : Ref 8} {d : ℕ} {y : Bool}
    (ht : pairPv v y) (s : State) (t : ℕ) (hs : models (nz v) s)
    (ok : leaf9 r d y s t = true) : outcome v r d y := by
  unfold leaf9 at ok
  dsimp only at ok
  split at ok
  · exact (gp_sound hs _ ok).elim
  split at ok
  · exact (shortage_sound hs ht ok).elim
  split at ok
  · rw [Bool.and_eq_true] at ok
    exact .inr ⟨_,hs.1 _ ok.1,.inl (cut9_sound hs ok.2)⟩
  split at ok
  · rw [Bool.and_eq_true] at ok
    exact .inr ⟨_,hs.1 _ ok.1,.inr (lowTest_sound hs ok.2)⟩
  split at ok
  · cases he : badCases[t >>> 3]? with
    | none => simp [he] at ok
    | some z =>
      rw [he] at ok
      exact (badCases_sound z (List.mem_of_getElem? he) v (exact9_sound hs ok)).elim
  cases he : moreCases[t >>> 3]? with
  | none => simp [he] at ok
  | some z =>
    simp only [he,Option.any_some,Bool.and_eq_true,beq_iff_eq] at ok
    left
    rw [← same_sound _ _ ok.1.1,← ok.1.2]
    exact (moreCases_sound z (List.mem_of_getElem? he) v (exact9_sound hs ok.2)).2.2

def works (z : Old × ℕ) := ∀ (v : I → Vec) (w : Vec) (y : Bool), realizes z.1.mask v →
    (expand z.1.ref).hit (append v w) 8 → pairPv (append v w) y →
      outcome (append v w) z.1.ref z.2 y
def rowCheck (z : Old × ℕ) (a b : Tree) :=
  (z.1.mask &&& univ full == z.1.mask) &&
    verify (leaf9 z.1.ref z.2 false) a (root9 z.1) &&
    verify (leaf9 z.1.ref z.2 true) b (root9 z.1)

theorem row_sound {z : Old × ℕ} {a b : Tree} (h : rowCheck z a b = true) : works z := by
  simp only [rowCheck,Bool.and_eq_true,beq_iff_eq] at h
  intro v w y hv hh hp
  have hm := root_sound hv hh h.1.1
  cases y
  · exact verify_sound _ _ _ (leaf9_sound hp) _ _ hm h.1.2
  · exact verify_sound _ _ _ (leaf9_sound hp) _ _ hm h.2

def checkAt (i : ℕ) (a b : Tree) :=
  (ranked[i]?).any fun z => rowCheck z a b

def batch (l h : ℕ) := ∀ i z, l ≤ i → i < h → ranked[i]? = some z → works z

theorem joinBatch {l m h : ℕ} (a : batch l m) (b : batch m h) : batch l h := by
  intro i z lo hi he
  rcases lt_or_ge i m with h₁|h₁
  · exact a i z lo h₁ he
  · exact b i z h₁ hi he

theorem oneBatch (i : ℕ) (a b : Tree) (h : checkAt i a b = true) : batch i (i+1) := by
  intro j z lo hi he
  have heq : j = i := by omega
  subst j
  rw [checkAt,he] at h
  exact row_sound (a:=a) (b:=b) h

theorem allBatch (h : batch 0 343) : ∀ z ∈ ranked, works z := by
  intro z hz
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp hz
  have ht : i < ranked.length := (List.getElem?_eq_some_iff.mp hi).choose
  have hl : ranked.length = 343 := by rw [← List.length_map (f:=Prod.fst),ranked_eq,old_length]
  exact h i z (Nat.zero_le _) (hl ▸ ht) hi
end Ququart.Coverage

/- Descent -/

namespace Ququart.Coverage
open Ququart.Local Ququart.Algebra Matrix
noncomputable section

def occurs (P : Pattern) (d : ℕ) :=
  ∃ (p : I ≃ Slot) (f : Bool), orientation p f ∧
    ∃ m, (m,d) ∈ targets9 ∧ ∀ q : Q 8, on m q = true ↔ P (p ∘ word q)
open scoped Classical in
def heightOf (P : Pattern) : ℕ :=
  if h : ∃ d, occurs P d then Nat.find h else 0

lemma occurs_iff (c : Chart) (d : ℕ) :
    occurs (pat c) d ↔
      ∃ (p : I ≃ Slot) (f : Bool), orientation p f ∧
        ∃ m, (m,d) ∈ targets9 ∧ realizes m (c ∘ p) := by
  unfold occurs pat realizes
  simp only [val_word]
  rfl

lemma min_le {P : Pattern} {d : ℕ} (h : occurs P d) : heightOf P ≤ d := by
  classical
  rw [heightOf,dif_pos (show ∃ d, occurs P d from ⟨d,h⟩)]
  exact Nat.find_min' _ h

lemma choose_row {c : Chart} (hc : valid c) (hb : ¬good c) :
    ∃ (p : I ≃ Slot) (f : Bool), orientation p f ∧
      ∃ z : Old, (z,heightOf (pat c)) ∈ ranked ∧ realizes z.mask (c ∘ p) := by
  classical
  have hex : ∃ d, occurs (pat c) d := by
    obtain ⟨p,f,hp,z,hz,hv⟩ := positive c hc hb
    rw [← ranked_eq] at hz
    obtain ⟨⟨z',r⟩,hm,he⟩ := List.mem_map.mp hz
    change z' = z at he
    subst z'
    refine ⟨r,(occurs_iff c r).mpr ⟨p,f,hp,z.mask,?_,hv⟩⟩
    exact List.mem_append_right _ (List.mem_map.mpr ⟨(z,r),hm,rfl⟩)
  have h : occurs (pat c) (heightOf (pat c)) := by
    rw [heightOf,dif_pos hex]
    exact Nat.find_spec hex
  obtain ⟨p,f,hp,m,hm,hv⟩ := (occurs_iff _ _).mp h
  rcases List.mem_append.mp hm with h0 | h1
  · obtain ⟨t,ht,he⟩ := List.mem_map.mp h0
    have eq : t.1 = m := congrArg Prod.fst he
    have hm' : m ∈ data.map Prod.fst := List.mem_map.mpr ⟨t,ht,eq⟩
    exact (excluded _ hm' _ hv).elim
  · obtain ⟨⟨z,r⟩,ht,he⟩ := List.mem_map.mp h1
    change (z.mask,r) = (m,heightOf (pat c)) at he
    obtain ⟨he₁,he₂⟩ := Prod.mk.inj he
    subst m r
    exact ⟨p,f,hp,z,ht,hv⟩

lemma pos_physical {p : I ≃ Slot} {f : Bool} (hp : orientation p f) (y : Bool) (i : D) :
    (p (pos (f ^^ y) i)).1 = y := by
  rw [hp,half_pos,← Bool.xor_assoc,Bool.xor_self,Bool.false_xor]

def phys (p : I ≃ Slot) (b : Bool) (i : D) := (p (pos b i)).2

lemma phys_bij {p : I ≃ Slot} {f : Bool} (hp : orientation p f) (y : Bool) :
    Function.Bijective (phys p (f ^^ y)) :=
  snd_injective (p ∘ pos (f ^^ y)) y (pos_physical hp y)
    (p.injective.comp (pos_injective _))

lemma replacement (c : Chart) {p : I ≃ Slot} {f : Bool} (hp : orientation p f)
    (y : Bool) (w : Vec) (i : D) :
    append (c ∘ p) w ∘ emb (f ^^ y) i = repl c y (phys p (f ^^ y) i) w ∘ p := by
  have eq : (y,phys p (f ^^ y) i) = p (pos (f ^^ y) i) :=
    Prod.ext (pos_physical hp y i).symm rfl
  funext j
  simp only [Function.comp_apply,emb,repl,eq,Function.update_apply,p.injective.eq_iff]
  split
  · change Fin.lastCases (motive := fun _ : Fin 9 => Vec) w (c ∘ p) (Fin.last 8) = w
    exact Fin.lastCases_last
  · simp [append]

lemma pivot_equiv (c : Chart) {p : I ≃ Slot} {f : Bool} (hp : orientation p f)
    (y : Bool) (w : Vec) (i : D) :
    pv (append (c ∘ p) w) (f ^^ y) i ↔ pivot c y w (phys p (f ^^ y) i) := by
  let k := phys p (f ^^ y) i
  let c' := repl c y k w
  have mat : block c' y = (block c y).updateRow k w := by
    ext a b
    simp [c',block,repl,Function.update_apply,Matrix.updateRow_apply,ite_apply]
  rw [pv,basis9,nz_quad,← Function.comp_assoc,replacement _ hp]
  change (Matrix.of ((c' ∘ p) ∘ pos (f ^^ y))).det ≠ 0 ↔ ((block c y).updateRow k w).det ≠ 0
  rw [← mat]
  apply det_depends _ (fun j => c' (y,j))
  ext v
  constructor
  · rintro ⟨j,rfl⟩
    exact ⟨phys p (f ^^ y) j,congrArg c' (Prod.ext (pos_physical hp y j).symm rfl)⟩
  · rintro ⟨j,rfl⟩
    obtain ⟨l,hl⟩ := (phys_bij hp y).2 j
    exact ⟨l,congrArg c' (Prod.ext (pos_physical hp y l) hl)⟩

lemma two_pv (c : Chart) {p : I ≃ Slot} {f : Bool} (hp : orientation p f)
    (y : Bool) (w : Vec) (ht : ∃ i j, i ≠ j ∧ pivot c y w i ∧ pivot c y w j) :
    pairPv (append (c ∘ p) w) (f ^^ y) := by
  obtain ⟨i,j,hij,hi,hj⟩ := ht
  obtain ⟨a,rfl⟩ := (phys_bij hp y).2 i
  obtain ⟨b,rfl⟩ := (phys_bij hp y).2 j
  exact ⟨a,b,mt (congrArg _) hij,(pivot_equiv c hp y w a).mpr hi,(pivot_equiv c hp y w b).mpr hj⟩

lemma extra_hit (c : Chart) (p : I ≃ Slot) (r : Ref 8) (w : Vec)
    (h : crosses c (axis r p) (other r p) w) :
    (expand r).hit (append (c ∘ p) w) 8 := by
  unfold crosses axis other at h
  rw [bracket4,bracket4] at h
  simp only [Ref.hit,Ref.h,Ref.g,expand,Q.val,append,show (8 : Fin 9) = Fin.last 8 from rfl,
    Fin.lastCases_last, Fin.lastCases_castSucc, Function.comp_apply]
  exact h

theorem descent_rule (cert : ∀ z ∈ ranked, works z) : Rule heightOf := by
  intro c hc hb
  obtain ⟨p,f,hp,z,hz,hv⟩ := choose_row hc hb
  have old : z ∈ oldCases := by
    rw [← ranked_eq]
    exact List.mem_map.mpr ⟨_,hz,rfl⟩
  obtain ⟨hu,ha⟩ := oldCases_sound z old _ hv
  refine ⟨axis z.ref p,other z.ref p,p z.ref.u,(old_hits _ _ _ _).mpr hu,?_,?_⟩
  · intro j
    obtain ⟨i,rfl⟩ := p.surjective j
    intro hi
    exact old_agree c p z.ref i f hp (ha i ((old_hits _ _ _ _).mp hi))
  · intro y w hw no ht
    have step := cert _ hz _ w (f ^^ y) hv (extra_hit c p z.ref w hw) (two_pv c hp y w ht)
    rcases step with h|⟨i,hi,h⟩
    · exact (no (extra_agree c p z.ref f y w hp h)).elim
    refine ⟨_,(pivot_equiv c hp y w i).mp hi,?_⟩
    rw [replacement c hp] at h
    rcases h with h|⟨g,b,hg,⟨m,d⟩,hm,hd,he⟩
    · exact Or.inl (good_labels hp h)
    · right
      exact lt_of_le_of_lt (min_le ((occurs_iff _ d).mpr
        ⟨_,_,orientation_comp hp hg,m,hm,he⟩)) hd

end
end Ququart.Coverage

/- Game -/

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

/- Checked9 -/
namespace Ququart.Coverage
set_option maxRecDepth 20000
set_option maxHeartbeats 64000000
theorem r0 : batch 0 1 := oneBatch 0 (nTree "ZF3xQxwo4OmKCBAXDxykHAAbDyy4GAAHDlipGAAEAB7k3xDAB8S") (nTree "ZF3xQxwo4OmKCBANAXDxy4GAAbDyqkHAAHDlqhHAAEAB7k3xDAB8SASDuyhHAACiRAAABV") (by decide +kernel)
theorem r1 : batch 1 2 := oneBatch 1 (nTree "ZF3xQx0s6v3OurAHMAbADdy4GADCqhHDlikHAAXDxykHAAAdADlipGABj0l2_FAApBr7w8sLBj80xNADlipGAABjy2tiuBATDvikHAACABABj88k5bFAbADdy4GAABzs7h9XAXDxykHAAAB10EEABr88m8XAB0TCAJCCZABr88k9X") (nTree "ZF3xQx0s6v3OurAEADlqjDAAA1NDTy4GAbDyqkHAABj4uu4YADOyhHABj4uu0XANAbDyqkHAAABj4uu4YASABipGABj4uu0XAHDlqhHAAAXDxy4GAAbDyqkHAABj4u4pL") (by decide +kernel)
theorem r2 : batch 2 3 := oneBatch 2 (nTree "ZD3xgx0c-vXLNBASAXyDxyhHAAAGDkqhHAAcDzyyGBjh3xbAB7k303LAAGAcDdyyGABr2h76YABqmGAcBtoDB9nDAGADvqhHADYyyGBqmGAc3D2yyGAAABloDAAB1_GEApABjm2tiGABjy2xPABj42xBAhAA3D2yyGAAABr-g7qMABqmGAACARA13B1wIBt_G3B7k303LBzpmtP") (nTree "ZD3xgx0c-vXLNBAXDxykHAAADzqjDAGADZiyGAAB16GAHABr4m-oMABs5BAAcDzimGAAByzEGAD0iyGAAAB1qDAEApAByzEAB7k30DABk5B") (by decide +kernel)
theorem r3 : batch 3 4 := oneBatch 3 (nTree "VHNru7q9tM_N2gAHATcADhikHADpyyGAAaBjtsrqiBBjtsr2gBAEAGAaAoABr80zwYABjtsr2fAoABr80zoYABlxEAB7kn5pMCCBABjhnt5MAAAcADpyyGDrihHAADNymGAAaAoABrn0n0NAB7kntpMAoABrn0nsNABjhvsPAAFALDdyyGAADtymGAB7yj25OCAJCCZABrjz8sX") (nTree "VHNru7q9tM_N2gAEAafDi6mGAAADtykHABqmGAAAoDpqmGAAADPymGAFAB60FABj01TAGABqmGADIqtEA") (by decide +kernel)
theorem r4 : batch 4 5 := oneBatch 4 (nTree "ZF3xQx2s__3OxrAHMARAXDtykHAANADXy4GBipGAbDhqtBAAABj80xpbADlipGADXqtBBinBADyy4GDlipGAASABjmuuutBABj0tugfAKADPinBApABj88k9iBAB7hn5pLACCBABqhHFARAXDtykHADXy4GABrkvr4gBAADXqtBAoAyABr420nvBABrm20_hBABrkvrghBACARA2yABz8kn9gBABz2pyvbAABz8knhhBCAJCCZAoABr09klZABr09k9X") (nTree "ZF3xQx2s__3OxrAEAoDty8EDyqsDAAByzEAGABy4GAByyG") (by decide +kernel)
theorem r5 : batch 5 6 := oneBatch 5 (nTree "VD3Rhxuf_-bP1oAGAPAdDdquCAAHDOibAAoA4Bl0IBljGABt9BAAXApADriyGAFABypGAB19BAFAByyGABlzDAAtAByyGABypGATAXDxiyGAAAByyGACBJAByyGAAKADhibAApA4B9zIB9iGAB9yDACBBABypG") (nTree "VD3Rhxuf_-bP1oAFAMAbAuADyq4GAADlqrCAAAAdB16BBt6BAADkieAAAdBtsDBlsDAAXAApADqymGAABieAABieAApAAoD0ieAB99FAB9rDACiJAAAGAoADty4GAABqrCAABqrCAEApD0qrCABl-FABl6BABBAAGAoABy4GAABqrCApABymGAABie") (by decide +kernel)
theorem r6 : batch 6 7 := oneBatch 6 (nTree "VD3Rhxuf__bPqlAHANAXvDxiyGAABizEAABizEAFADpyyGABypGAd4D3i4GAABquCAADQquCDRibAEAoABj88mwlBABjmuyjGABsbAlAA4D3i4GAADGibAABypGAACABA14Bj88kxlBBjz8k1lB4BjkvyrgBBjkvyjGAAGADdquCAAoA14Brt8hxlBBrn8h1lB4Brhn2rgBBrhn2jGABr5pjxZCBZAxA1Bzz8k1qBBz01xzaABz2h2rY") (nTree "VD3Rhxuf__bPqlAEADxynED0qrCAFAMADXq4GAABt_FAAB1_FAGAHABjxlnhNABjhvypMABrkn2pMAXDxymGAAAdD0qpGAAFDjq4GAABsb") (by decide +kernel)
theorem r7 : batch 7 8 := oneBatch 7 (nTree "VD3Rhxuf__aPDCAXaABizEABiyGAFAtA3D2yyGAAA2D3ypGAAABjyuy7YADuypGAABjy7m8XAAoAD2qmGAAABjyuyrbAABjmuy3gB") (nTree "VD3Rhxuf__aPDCARAXoAxDxy4GAAAdD0iyGAAABq4GAApADqynEAABz09k9aAAMABrkn-giBABrmujzdAApAAuDxynEAAABjhvugiBAAAFABykHABZAdApAuD2qpGAAABy8EABiyGAAuABq4GAABz09k1aAMApAuDxymGD2qpGAAAoABy8EABjymnzdAABy8EAEAoADxy8EBlvEABj01tuLABR") (by decide +kernel)
theorem r8 : batch 8 9 := oneBatch 8 (nTree "VHNKOqu_rNuJCBAwD2q0FAAARDeq8EAAHDWizEAAEAoAB7mm5hGAB7ymtNAB0L") (nTree "VHNKOqu_rNuJCBAMARDe60FAAwD2q8EAAHDW6nEAAEAoABzhntZABjp-4KABzkn2BAsD0qnEAACxJAAAoAB1hBAB9gB") (by decide +kernel)
theorem r9 : batch 9 10 := oneBatch 9 (nTree "VHPru_u__M_NkNAEAxDx68EAAZDc64GAADBymGDlikHAAAZADi64GAByyGAA6AHAS0DxieAAABjnk7qbADlikHABj4z8oSAjuBz80z4cBz80zgduBz80z8cBz80zkdAAHADOieDlikHBj4z8kSABz80z0bAAFAD2yyGD3ymGACDJA6AAAXABjkn5lNABjknt5MAAABj01n4M") (nTree "VHPru_u__M_NkNAGAXDi68EADty4GDPypGBqmGAD0qmGAAAHfBr80zwYBr80zoYfBrn0n0NBrn0nsNAAMAfDi60FD2q8EAADtykHAHADlymGDOi8EBjsz80PABj01n0NAaDg6mGD0quCAABrsz0xL") (by decide +kernel)
theorem r10 : batch 10 11 := oneBatch 10 (nTree "VHNru7u_vN_N2gAHTcAlDlikHADtymGDwynEAADpyyGDsyzEDWi0FAAAaANDcizEAACABApAB9yEAB9vEAAoAsAB1yEAB1wEABtxEAAAqADsq0FDpyyGAAADiq8EAoABtyEAB9wEGAqADsq0FDpyyGAACAJAoABlzEAB1xECARCBZADtymGBynE") (nTree "VHNru7u_vN_N2gAEAafDi6mGAADlynEADtykHABqmGAAAuDxynEAADkqmGDoqnEAAGABqmGADIqtEA") (by decide +kernel)
theorem r11 : batch 11 12 := oneBatch 11 (nTree "NHOnvte_zFzOPAAotDx6tEAAADOytEAAZDg6pGADby8EBq0FAkADby8EAAABjk3cAAeADg6pGAFADOytEADsiuCABjyru2gBAHABj4ruyQABrknnPAANDsq0FAAjD3ytEAABr4mtD") (nTree "NHOnvte_zFzOPAAGALADg6tEAAoDpquCDtieAADO6xFABqtEHDOi8EADsqtEBj01n0gBAFAB6xFABj01cAaADkquCHABqtEAjABjx1nwQABzpm5NAABjy-k7MAAaADpquCDsqtEAAFADO6xFtABzkntxQABj80zMABR") (by decide +kernel)
theorem r12 : batch 12 13 := oneBatch 12 (nTree "NHOnvte_3N_NsHAGANDcq8EAATqADwqxFAAoBzz0zovBBrpm7ygBAAoABjx1zsYABjx1zoYAFABytEAoABj80nwNABj80nsNAkAqADwqxFAAEAjo6B7pm5hvBBrmm76Q6Brpm7mgBB7ymtpgBo6Bzn0zghBBrmm76Q6Brpm7mgBB7ymttgBABzx1z0MACAJAoAB7x1zgNABlwEAAFAtABr5pyjNABrpmnrMAB7x1z8MAMAfD2y8EAASDfizEAA0Bjm-yqJBjm-yuJAEABjzsyllBABj4zx5FAAStABj5h-ijBABj5h-ifAABjxt45ZACARADfytEAtA6Bzn0z8gBBzn0zsdABzxl-ub") (nTree "NHOnvte_3N_NsHAFAD2qzEAASDf6xFDuyhHAAAGDV6tEDkypGAAEABytEABjkn5pMATDg6tEAAAHABzx1zgNABzhn5pMA4D2qnED3izEAAAAAB7k_kpL") (by decide +kernel)
theorem r13 : batch 13 14 := oneBatch 13 (nTree "NHPnv_e_7FzOWCAHADdipGABq0FAAeAkDi6pGAAoDp6tEABqxFqDyqxFAAAB9xEoDpqmGAARABytEAB7uqumYFAjD3ytEAAABrx1tYABrth78FADk6tEAkD3qxFABzz0zkYABytE") (nTree "NHPnv_e_7FzOWCAEAjDi6yGAByzEAAkDi6mGAAAoDpypGAHDIymGAAB13BAHDIymGAABzpm5VAsDsqtEADa6tEB6nEASAB6zEABJ") (by decide +kernel)
theorem r14 : batch 14 15 := oneBatch 14 (nTree "dHOvvt-73N_NpHAEAZDc64GADk68EAADIy8EADwieAjBj5xzuxBBj5xz6KADr68EAADfytEAB74m5tkBAHANArAD2ixFAAADwi0FAAGAB1iEABj4m5pGACCBA6AAAB1zEAAAB9RAqABqxFAABtwECBJCCRAD2y8EDwytEBtiE") (nTree "dHOvvt-73N_NpHAFAD2qyGADI60FADf6xFDuyhHAANDc68EDry4GAADg6tEBypG") (by decide +kernel)
theorem r15 : batch 15 16 := oneBatch 15 (nTree "dHLvv3-7bE7OJAAoDt68EDp6tEAAAHDIiuCDOieAgADe64GDa6pGAAeAFARAB8-BABkFABsSAAB0M") (nTree "dHLvv3-7bE7OJAAaAgADf6yGDb6mGAAAfAAHDIymGADuyyGAAoDpypGBr01zgGABl5BoDpypGADNy4GABt3BFARABjx1nYABrx1zYABj01cAAHDOyyGoDty4GBj01ngGAB91DAoDty4GB10DABjx1nYAGARDe68EDty4GAAB6tEAFAMStxBt4FB9zFAB91FtxBt3FBj80zMABl1FAtxB93FBtzFABr80nMABR") (by decide +kernel)
theorem r16 : batch 16 17 := oneBatch 16 (nTree "dHPvv_-__E7OiTAHMQAAsDviuCAB68EAAhDgirCAB64GAB64GAAdDdipGAD3qyGAAsB93BB12BACBBASABtgHABt5BAKAZDg6pGAB64GADrieAB6tEAdDhi4GAsB90DBl0DABl2DEAZAgDe64GAB6pGAB6pGACBZDt68EDp6tEACBJCCRALARABl6FABt0FABl3F") (nTree "dHPvv_-__E7OiTAFAMfD2q8EAADOitEAB6yGADf6xFAAB6mGAGANDc68EADP6tEAB6mGADg6tEABymGADW6zEDryyGDvymGA") (by decide +kernel)
theorem r17 : batch 17 18 := oneBatch 17 (nTree "dHv_-_-__M_NiTAGJAZgDe64GADW6yGBqeADNqbDOieAAvDt68EADl6zEDoqbAAADf6yGADNqeDDibDBypGDPqhHAAHANAbAD2qkHAAADhqhHAsB9sEBj4mtpGA6AAABtzEAAAB1RAbABqhHABlyECBJAD2y4GDhypGAAB1rEHAKADe64GADW6yGDOibDr68EDBymGDlikHAACBBAD2yyGDhymGAAB9rECARCBZADt68EDu6zEA") (nTree "dHv_-_-__M_NiTAFAMfD2q8EAARDe60FDtykHAADf6xFDV6tEDuyhHDkypGAADHqzEADtykHADV68EASDD6zEAlvBjt0zsRBjt0zsRvBrx9yoBBrx1zkBADlymGABr09y8kBAeDf6xFD2qzEAByhHADuyhHADW6zEAGDN68EDkqmGABrx9y8kBAlvBj80zsRBj80zsRvBr09yoBBr01zkBAGANAZDe68EAADE6mGDry4GDPypGBqmGAB6tEAaDf6zEAADE6pGDryyGBymG") (by decide +kernel)
theorem r18 : batch 18 19 := oneBatch 18 (nTree "98ueN_5rqX8PDCAkD3i0FAAANADSq4DDcixFAAEADj60FLAQZBjr64sYBjr64sYZBjy7kxNBjy7kxNAQZBzk_pEBzk_pEZBzk_pEBzk_pEABjr64oXANADxq4DD2ixFAAAnuDx60FAAAABjr64kYAALABjr640YAB7kn74zB") (nTree "98ueN_5rqX8PDCAZk2D3ixFAAALDT6xFAAADM6pGMDd64DAADjq4DBz4-4OAAQDui4DACiBAAB7kn59aAAAMAB64DABz4mtpaANAyDxyyDAABq0FAAntAByxFAAABt5DAAMDd64DAAB9nIAAQyD3i4DAAAMDd64DAALDT6xFAADjyxFBrk_pOAAALAB6xFABrpm-oaAFAnD3ipGALDT6xFAAMDd64DAABtgCMADi64DAANABrpm-saABrpm-8ZALDT6xFAA7Brk_pOBrk_pOAAB94D") (by decide +kernel)
theorem r19 : batch 19 20 := oneBatch 19 (nTree "VHv7_vp67_aPxTAFAIASDay5BADv6tEADDiyDAANDsiyDAADg6pGABjj7khgBALArAA3D2yzEAAARAATABjymthZABj4rjtXAAB9YAARABrymtxYABr4jntXACDRASABjymttYABliIAEAZADg6pGAGAB6tECDZAyBjj740eBjj748eAB6tECCBCDJABixF") (nTree "VHv7_vp67_aPxTAFAMRfDe60FAAGDH6tEAADW6nEBymGAAADe68EDty4GADP6tEAABypGAARDty4GADPypGAABypGAHAuD2qpGAAABi5BADty4GBypG") (by decide +kernel)
theorem r20 : batch 20 21 := oneBatch 20 (nTree "VHv7_vp67_6PxTAFAMOADey4DAB6pGAqADyy8EDnyzEAAB9oHACDRASA7BtnIB9_BABtiIAAIADay5BDt68EDuiyDDv6tEAAxATAdABt1DABlfAB9xDAABt0DAEAZAB64GAB68ECCBCDJABq0F") (nTree "VHv7_vp67_6PxTAFAMRfDe60FADjykHAADP6tEBy4GAAADe68EDty4GAABypGAARDty4GADPypGBipGABypGAHAuD2qpGAABi4GADty4GBypG") (by decide +kernel)
theorem r21 : batch 21 22 := oneBatch 21 (nTree "VHv7_vp67_ePxTAFAIASDay5BADNy2BDv6tEAADby2BDq6nEAALArAA3D2yzEAAADwynEAABlhEAARAATABlgHABl7GAAB1ZAARA6BtwIBtqEABt-BACDRADzynEAAB1-GAEAZADg6pGAGAB6tECDZAB6nEAB6mGCCBCDJAD2ixFTABi0FABr010F") (nTree "VHv7_vp67_ePxTAFAMRfDe60FAAGDH6tEAADW6nEBymGAAnDty0FDyq4DAAB6tEAATDvymGAADe68EBy4GABypGAARDty4GADPypGAABypGAGADty4GD2qmGAABymG") (by decide +kernel)
theorem r22 : batch 22 23 := oneBatch 22 (nTree "JHtF_7V9t2TPBAAjDi6hHAAnDp6xFAAHDJiyDAAGAARZz5BrpusnEBrmu4vE5BrpusvEBrpus3Ez5Brhvj_CBrhvjvD5Brx9hjDBrx9hzDZz5Bryuy_CBryzxjD5BryuyvDBryzxzDz5Brk3t8BBr0tukC5Brk3tkCBrk3toCA") (nTree "JHtF_7V9t2TPBAASAjDi6xFAAnDpyhHAAHDJyyGAAGAARZz5Bj-gnlEBjmus9C5Bjn088CBjhvy9Bz5Bj-gntEBjmushD5Bjn08sDBjhvylCZz5Bj7g7sEBjmustD5Bjn08gDBjx1xlCz5Bju6k1EBjyujxD5Bjz0zwDBjkvuoCAAaDc6yGAAC3ZAAARAZAB9sCAB1rCAB9qC") (by decide +kernel)
theorem r23 : batch 23 24 := oneBatch 23 (nTree "JHtF_7V9t2zPBAAjDi6hHAAnDp6xFAAHDJiyDAAGARZiAz5Brkvr-HBr4uuiI5BrkvriIBrkvrmIABr88myGAz5Brkvr6GBrkvrmH5Br09p-GBr09puHAZz5Br4uu6GBr4zt-G5Br4uumHBr4ztuHz5Brk3twCBr0tu4C5Brk3t4CBrk3tkDAB0gC") (nTree "JHtF_7V9t2zPBAASAjDi6xFAAnDpyhHAAHDJyyGAAGARZiAz5Bj47poFBj4urkE5Bj80nkEBjkvu8CABsHAz5Bj47psFBj4uroE5Bj80nsEBjkvugDAZz5Bjs7msFBj4ursE5Bj80noEBj01tgDz5Bj47pwFBj4urwE5Bj80nwEBjkvukDABj4jnZAaDc6yGAAC3ZAAARAZAiBttCBtsCAB9rCABlrC") (by decide +kernel)
theorem r24 : batch 24 25 := oneBatch 24 (nTree "JHtF_6V9t2zPBAAjDi6hHAAnDp6xFAAHDJiyDAAGARZz5BrkvrqIBr4uuuI5BrkvruIBrkvrmJz5Brkvr-GBrkvruH5BrkvryHBrkvr6HZz5Br4uu-GBr4uuyH5Br4uuuHBr4uu6Hz5Br47m4CBr8srkD5Br42nkDBrk3t0DA") (nTree "JHtF_6V9t2zPBAASAjDi6xFAAnDpyhHAAHDJyyGAAGARZz5Bju6ktFBjyujtE5Bjz0zsEBjkvusDz5Bjy7hxFBjyujxE5Bj80n0EBjkvuwDZz5Bjj7ywFBj4ur0E5Bjz0zwEBj01twDz5Bj47p0FBj4ur4E5Bj80n4EBjkvu0DAAaDc6yGAAC3ZAAARAiBltCBlsCABtqC") (by decide +kernel)
theorem r25 : batch 25 26 := oneBatch 25 (nTree "ZHrN-m1_f_vOOAAZgADe64GDDibAnAvDx68EAABy8EAvDx68EAABr8suiXAAoDt68EABqbAAiAnABzm-mmfABz0l-gYABz2xt6XAvADt68EABqbAADDibADNy0FAAwD2y8EAAAB9oC") (nTree "ZHrN-m1_f_vOOAApvADuyzEAAFAGANADNy4GHZwABq0FABz4mtlgBAABr8k-0hBZwABq0FABzymttQAABrzk-4QABrm-mmfAHABrsrjhNABrzk2xMAGANDTy4GAABRABr8s4xLAARZDe68EADDi4GAnABq0FABjkvu4BAHDf6zEAABr8k-kgBAwADzqzEABrzk-sQABinEADVibDDi4GAwD2qzEAAABjhvy9TANADf6zEAAGADNy4GDVq0FBr0ts_YABZArAAFDUinEAAxBj8k-gRBjp-mmQAABr0tszM") (by decide +kernel)
theorem r26 : batch 26 27 := oneBatch 26 (nTree "ZHrN-m1_f3PPrJAHKADOibAGDoqbAAByzEAMASDfyxFAAwD2yzEAAADVqzEAACCBADwqzEBl3HAJARDwqbAADfyxFByzEADfyxFAwD2yzEAAAZBru6hzNBru6hvNACBJAByxF") (nTree "ZHrN-m1_f3PPrJAGARDty4GAADlyzEAASBz4mtpgBBz4mttgBAHaDf6zEAByyGAADsq0FBixFAZ2D3ixFAAAAABz4m21LAADuyzEAAwABjnh-0UABjpu49TAASDf6zEDuyyGAABqxF") (by decide +kernel)
theorem r27 : batch 27 28 := oneBatch 27 (nTree "ZHrN-m1_f3vPDAAZgADe64GDOibAGAvDx68EAAAwD2y8EAAAB8KADzyzEAABzzk-YADt68EABqbAvADt68EABqbAADOibABy0F") (nTree "ZHrN-m1_f3vPDAApAvADuyzEAAFATDgi0FAA2Bjk3nyjBBjk3nmRATDgi0FAABj808gRAASDf6zEADni0FDVibBi4GABi0FANAGARDe68EDty4GAA2D3ixFAAABz4mtxgBAFASinABj4jn5RABZABj47kxRAiBj47k9RBj47khBABrpujrLA0AFAnAxBz4mttfBzp2zudABj42nqYABRAABj4ztqY") (by decide +kernel)
theorem r28 : batch 28 29 := oneBatch 28 (nTree "ZHrN-m1_d3vPrJAFARDey0FAADk68EAAwAABjk3n2tBAABj474mYAHKDRieAABi8EwADyy8EABqnEAAEADV64GB68EAAEAZDe64GAAB68ECCBCDJAD3qzEBljC") (nTree "ZHrN-m1_d3vPrJAGARDty4GADV68EADDyyGAjwABjt001VABjhvy1UwABjj7y0UABj4ur8TAHDlyyGAAwABq0FABz4mt1gBZwADyq0FAAAjBjpu41VBjy7h1UAAEAjBjpu4tFBjy7htEAAAjnAwA7Bju6klWBrzk-8QABjyujxFA7Brzk-wQBrzk-wQAnAwABju6klFABjy7hxEABj47p0FAASDf6zEDuyyGAAEAiBjsj78RBjs740RABzmuyrL") (by decide +kernel)
theorem r29 : batch 29 30 := oneBatch 29 (nTree "ZHvN-v1_9_PPxTAHMATaDginEADGinBAADSinBAAJADf6hHDrqbADj6xFDVqnEBitEABqzEAKAB6xFACCBAD0qzEADPqxFAEAgDf6yGADr6zEADj6xFBq5BAB6zECBJCCRAwD2qnEAABqxF") (nTree "ZHvN-v1_9_PPxTAFARDe60FADO6xFAADf6xFADjipGABqzEAGAZDe68EDyq0FAAADD6zEAAaDf6zEDzqxFAADSy0FByyG") (by decide +kernel)
theorem r30 : batch 30 31 := oneBatch 30 (nTree "ZHvN-v1_93PPONAHKAnADx6xFAAFADf6hHDPinBADVqnEBitEAD0qzEADPqxFABrz08kSAAjDi6hHADoieBi0FTlDiinBAADoieABjy-kjuBADVqzEvDxqbAABj47kjuBADoi8EACBBBi0FAGAJAjDi6hHADpq5BDrqbDVqnEAtDxq5BADVqnEABrtssvlBAADVqxFAvDxqbAABsLABqxFCARADf6hHADx6xFAB74mt9e") (nTree "ZHvN-v1_93PPONAFAXADe60FDf6xFAAHaDzqxFAAABy0FAZDyq0FAAAvBt_BBzmm59PADji2BAzBltIBzymtlQANAZDe68EDyq0FAAB6zEACxBC3RAABy0F") (by decide +kernel)
theorem r31 : batch 31 32 := oneBatch 31 (nTree "ZHvN__1__-3OiTAGANPADtq4DADPq5BAFAB6kHApBj8k2xjBBj8k2lRAbADyy4GDZqmGAAArBj4m5xjBBj4m5lRACDJAdATABrkn5pPABj0l2pYABjkn5pYAAQADe6kHDgirCDhinBDpqmGAAAiASAlrBjjj-6RBjjz8yRrBjjz8-RBjjz8iBABrymttdArBjjj-6RBjjz8yRAHAKADqi2BAAB6kHACBBABy4GCARCBZADe6kHADq60FA") (nTree "ZHvN__1__-3OiTAFARDe60FADO6xFDjimGADWi0FADJy4Gz5Bj47pgmBBju6h7oB5Bjt0x7oBBjz0n2TADf6xFAAHZDc64GABz4mtheANnABr8k-keABt2BnABr8k-oeAB91BAAZDc64GABzymt9PABrzk-gQAGADty4GADV68EAADuyyGAAB64G") (by decide +kernel)
theorem r32 : batch 32 33 := oneBatch 32 (nTree "ZHvN_-1__-3OBAAiDi6kHAAnADt60FDyy4GAAGADJq4DARSZaz5Bj5psvFBj2p4zF5Bj5pszFBj5ps3Fz5Bjt8hvEBjt8h3E5Bjt8hzEBjt8h7EAz5Bj5psvFBj2p4zF5Bj5pszFBj5ps3FZaz5BjuyxvEBjuyxzE5Bjuyx3EBjuyx7Ez5Bjz8muDBjjznyD5Bjz8myDBjz8m2DAz5BjuyxvEBjuyxzE5Bjuyx3EBjuyx7EAZaz5Bj5psvFBj2p4zF5Bj5pszFBj5ps3Fz5Bjt8hvEBjt8h3E5Bjt8hzEBjt8h7EAz5Bj5psvFBj2p4zF5Bj5pszFBj5ps3FASaBz0l-oYBjt8h3UaBjuyx3UBjz8m-TAnADx60FD2y4GAAANwDxq4DAAADDirCBz0l-sbABirC") (nTree "ZHvN_-1__-3OBAARXAiDi60FADninEADtykHDpyhHDJyyGDVibBi4GAnDqykHAAADJy4GADO6xFDW6yGz5Bj47pomBBju6h_oB5Bjt0x_oBBjz0n-TAZgDe64GADW6yGDjq4DAAC3ZAAAiHBjz8minBBjhvy9SHBjz8m-SB1hDADf6yGAHBr8k-geBrzk-8PAZgDi64GADlibADpyhHDyq4DDJqxFBi0FAADf6xFDuyhHAHBz4mtheBzymt9PASAjDi6xFAnDpyhHAADDi0FAz5Brnk2pQBjmus1U5Bjn080UBjhvy9TAnAHNBr8k-keBr8k-oeABrzk-gQAANBl2BB11BAAB7kn55b") (by decide +kernel)
theorem r33 : batch 33 34 := oneBatch 33 (nTree "ZHvN__1__-XPeJAHQAAcAAjDi6hHArDuiyDADPi2BDpyyGBihHAApDzihHAATRZdBrkvr6UBrpuszUABrkvriUZdBr4uuiUBryuy3TABrkvryCAZBrmu4zUBrhvj3TADZirCDPinBAADu6xFDPi2BAAgABj800hkBABrrqynQAAcADzihHDZipGAAXABj4u4hkBABrnsjnQACCBAdATABjkn5pcABj0l2tYABjkn5tYAJAtA0Dxq5BAAADf6hHDzyyGBqmGAAjDi6hHARZz5Brkvr6UBr4uuiV5BrkvriVBrkvryFz5BrkvriUBtjF5Br09p-DBr09pyEZz5Br4uuiUBr4zt-D5B9-HBr4ztyEz5BrkvryCBr4zt6C5Br09p6CBr88mmDARXAAZz5Brz8y6sBBrjzz-sB5Brz8y-sBBrz8y6Jz5Brz8yiqBBrz8yyqB5Brz8ymqBBrz8yuIAAB8LAAZz5BrjzziqBBrjzzmqB5BrjzzyqBBrjzzuIz5Brk3t4GBr0tu8G5Brk3t8GBrk3twHACBJAByyG") (nTree "ZHvN__1__-XPeJAGARXADry4GAAFDIykHAADui5BDPixFBi2BAADjipGACiBAHZAjBjkvuwmBBjkvruTAB70l29bAjBj5h5tTBjpus3BAAZgDi64GABq0FADji2BAAAB7kn59bSAjDi6xFAAnDuipGDzi2BAAHpDuyyGAABj4uroJAz5Bj5h5pFBjpu4lE5Bjt00lEBjhvy9CADjipGADDyyGz5Bju6klEBjyuj9C5Bjz0z8CBjkvu-BAB6yGAAEAgDi64GD2q4DAABi5BAAXDi60FDxykHAABipG") (by decide +kernel)
theorem r34 : batch 34 35 := oneBatch 34 (nTree "ZHvN__1__-3PTAAnADt60FDu6xFAAAiDi6kHAGADJq4DARSZapAz5Bjkn7yJBj4z82J5Bj0942JBj88y6JABj094qJAz5Bj094-HBj88yiI5Bj094qIBj88yuIApAz5Bjkn7yJBj4z82J5Bj0942JBj88y6JABj094qJAZaz5Bj4z8-HBj4z8qI5BjszziIBjszzuIz5Bj88y6GBjszz-G5Bj88y-GBjk3xxHAz5Bj4z8-HBj4z8qI5BjszziIBjszzuIAZapAz5Bjkn7yJBj4z82J5Bj0942JBj88y6JABj094qJAz5Bj094-HBj88yiI5Bj094qIBj88yuIApAz5Bjkn7yJBj4z82J5Bj0942JBj88y6JABj094qJAHDJiyDAAB8gCAADJq4DAjDi6hHAABjz8yuG") (nTree "ZHvN__1__-3PTAAZgAiDi64GAAApDuibADNykHDyq4DDWi2BANBlnHB9mHAADNizEADyixFAByhHAAnDqykHAAADJy4GASjDi6xFAAB8HADW6yGBixFAAy2D3i5BAAADN60FDO6xFAABi2BAaAjDi6yGAAARDtiyGADOyhHDzqyDANBl-GB99GAnDuipGDzi2BAAHrDzi0FAANBl9GB88BAz5B9tIBljF5Bt-HB98EAADN60FDjipGADDi0FAz5B05CBkY5B0vCBjkvuwCAARFAB60FABRAB6xF") (by decide +kernel)
theorem r35 : batch 35 36 := oneBatch 35 (nTree "ZHvN_-1__-3PBAAiDi6kHAAnADt60FDu6xFDyy4GDzyyGAAGADJq4DARSZapAz5Bjkn72JBj4m-6J5Bjkn76JBjkn7qKABj094uJAz5Bj094iIBj094mI5Bj094uIBj094mJApAz5Bjkn72JBj4m-6J5Bjkn76JBjkn7qKABj094uJAZaz5Bj4z8iIBj4z8uI5Bj4z8mIBj4z8mJz5Bj88ymHBjszzuH5Bj88yuHBjk3x5HAz5Bj4z8iIBj4z8uI5Bj4z8mIBj4z8mJAZapAz5Bjkn72JBj4m-6J5Bjkn76JBjkn7qKABj094uJAz5Bj094iIBj094mI5Bj094uIBj094mJApAz5Bjkn72JBj4m-6J5Bjkn76JBjkn7qKABj094uJABiyDAjDi6hHAAAnDq60FDp6xFAAABq4D") (nTree "ZHvN_-1__-3PBAARXAiDi60FAArDzinEADtykHDVq4DADOyhHANB89BBs9BAADtiyGDVizEAByhHAnDqykHAAADJy4GADO6xFDW6yGBixFAZgDe64GADW6yGDjq4DAAC3ZAAAHijBlmDB1gDABtjDijBtkDBj47psBAB9hDADf6yGABqyDAZgDi64GAADyixFADuyhHDWqyDANBkgCB0_BAADf6xFDuyhHAASAjDi6xFAnADuyhHDzqyDAAHrDzi0FAANB98GB08BAz5B1tIB9iF5Bl-HB18EAnDpyhHAADDi0FAz5Bj47pgFBj47p8D5Bjs7m8DBj47p4CAABt9C") (by decide +kernel)
theorem r36 : batch 36 37 := oneBatch 36 (nTree "ZHvN__1_9_XPeBAOAjDi6hHAnADu6xFDzyyGAAADVqnEADDitEARz5Bs5CB8X5Bryuy3IBryuyjJz5Br8sr4GBr8sr8G5Br8srkHBr8srsHAHDZirCDPinBAAnADx6xFD2yyGAAADVqxFARXz5B1uIBtkF5BlgIBt-Ez5BtuIBlkF5B9_HB99EAz5Br0tu8HBr0tuoI5Br0tugIBr0tusIA3D2yyGAAHABinECCRAAADZipGADsqnEBqxF") (nTree "ZHvN__1_9_XPeBARXDi60FAAAnDqy0FDzimGAAADJy4GDZiyGAADjipGDzinEAAAZgDi64GAADjipGADJq0FAaz5BluIB1jF5B1-HBl9Ez5BttIB1iF5B99HBt8EADji2BAADf6xFHB9mDB1mDnADxy0FAADf6xFDzqyDBipGASAjDi6xFAAHDJyyGz5Bj01t0JBjkvugI5Bj01toIBj01t8GAz5Bjth2tFBjpu4tE5Bjt00pEBjx1xhDAHDJyyGz5Bjs7mgIBj4urkH5Bj80n8GBj01t6CAz5Bjr64sEBjyujtD5Bjz0zgDBj01tmCAB6yG") (by decide +kernel)
theorem r37 : batch 37 38 := oneBatch 37 (nTree "ZHvN_-1_9_XPCBAOAjDi6hHAAZDsqnEDwqxFAAHDsitEADj6xFDzi0FAAnDp6xFAARz5BryuynqBBryuyvI5Bryuy7IBryuynJz5Brs7p8GBryuyzH5Brs7psHBryuy7HAnADx6xFD2yyGAAAADDirCDVqxFARXz5Br47moyBBr47mszB5Br42nwyBBl-Ez5Br47msyBBr47mwzB5Br42n0yBBr42n4zBAz5Br8srgIBr8srsI5Br0tukIBr0tukJA3D2yyGAABinEAAw4D2qnEAAABinEAAATDginEAAB18G") (nTree "ZHvN_-1_9_XPCBARXiDi60FADJy4GDZiyGAAASAByhHAADW6yGNBr8k-0eBr8k-8eAiADzinED0iyGAAAaDc6yGAHBz4mt5fBzmm59PABz4mt9fSAjDi6xFAAAnDqy0FDpyhHAAHDJyyGZaz5Bj80n8sBBjkvuwpB5Bj80nkqBBj01tkoBz5Bj47potBBj4ur0pB5Bj80nsqBBjkvuwoBAz5Bj80n4JBjkvukI5Bj80nsIBj01tsHADVq0Fz5Bjnh-wFBjpu41E5Bjn08wEBjx1xxDAAZDc64GAnABy0FAHBj47p8oBBju6k9TAnDpqyDAAHDJyyGz5Bjs7msIBj47psH5BjhvyzHBjkvumDAz5Bjr64wEBjy7hxD5Bjz0zkDBjkvuqCAZADyq0FABJABy0F") (by decide +kernel)
theorem r38 : batch 38 39 := oneBatch 38 (nTree "ZHvN__1_93fPeAAYAjDi6hHAnADu6xFDzyyGAAARDwqbAANBrpu4vxBBrpu4zKADDieDVqnEAz5Br47m8HBrs7pgI5Br47mgIBr47mkIAHDZirCDPinBAnADx6xFD2yyGAAADVqxFDNqyGAvAz5Brk3twJBr0tu0J5Brk3t0JBrk3t4JABr42noJAyDx6xFAAGAD0qzEADPqxFABrz08oSABi4GAACCZABqyG") (nTree "ZHvN__1_93fPeAAZgDi64GAAAnDqy0FAAADJq0FARSAAz5Bjkvu4sBBjkvugqB5Bj01tgqBBjz0z6GAABsaAAz5Bj01t8sBBjkvuwqB5Bj01tkqBBjz0z-GADji2BAARDT60FAHjz5Bjkvu4sBBjkvugqB5Bj01tgqBBjz0z6Gz5Bj47popBBj4urgoB5Bjx1xjoBBj80n-Cjz5Bj5h55UBjpu4hU5Bjt00hUBjhvyxCz5Bj-gnlEBjmus9C5Bjn088CBjhvy9BADf6xFDDyyGz5Bj7g7sEBjmustD5Bjn08gDBjx1xlCAAnADxy0FD2q4GAARXDi60FADJy4GAAz5Bjkvu8sBBjkvukqB5Bj01twqBBjj7y-GAADf6yGDDqxFz5Bj-gntEBjmushD5Bjn08sDBjhvylCSAAjDi6xFAHDJyyGz5Bjkvu4JBjkvusI5Bj01tsIBjkvuwHAz5Bj5h5xFBjpu4xE5Bjt00xEBjhvylDAHNvDxyyGAABj47pkIAz5Bj47pkIBj4ursH5Bj80nsHBj80nmDAvAz5Bju6k1EBjyujxD5Bjz0zwDBjkvuoCABju6k1EA") (by decide +kernel)
theorem r39 : batch 39 40 := oneBatch 39 (nTree "NHv3_vd_9_9NPAAaAjDi6yGAApDr6zEAADJiyDAAApADx6zEAADIy4DDNy2BAZn5BlzHB96E5B9wHBt5En5B9yHB16E5B1wHBl5EAAwDxiyDAAADNy0FBy4DAyDx6zEAAcDfijDAAGABqzEAB15GAADey4DDHyyDBijD") (nTree "NHv3_vd_9_9NPAApAzDxynEAADVqrCADHqmGDNiyGDDi4GAAAZAAntABqyDAAHDJ6zEAARBtRBlRAALDsqzEADDyyGAAHAB6zEABltBAASADTyyGABRADHqyGBtqBAAXADg6nEADO6zEABZABqyD") (by decide +kernel)
theorem r40 : batch 40 41 := oneBatch 40 (nTree "NHv3_vd_9__NDBARXAfDey0FADHyyDDEy2BAABijDAQABiyDADzynEADmy8EAABz4mt9RAfAw2D2y8EAAADfytEDVqxFABy4DAAADxq4DADdy4DDf6hHAAAOABy4DABytEAAhDiy4DAABq4D") (nTree "NHv3_vd_9__NDBALSAXAeDf6xFADP6nEADtiyGDli4GAByhHAADf6zEADP6nEDjqyDDsqxFAByyGAeADzqzEAAEABynEAGABqnEABrsrrwNADWi0FABynEAhAaADg6nEAC2ZADjqyDAADpqyGABynEAAZeAD0qnEABJAABynEAAnDzi2BAABrxtumgBASAaADf6zEADP6nED2qxFADlyyGDtiyGAADxyyGADVqrCDZqpGAAaADg6nEAABqyDAAzDxynEAAAB1qB") (by decide +kernel)
theorem r41 : batch 41 42 := oneBatch 41 (nTree "NHv3_-d__2TPDAAYAejDi6hHABihHADdihHADV6pGBy5BAhADfyyDDjyyGBihHAAnDu6xFAAB6tEAtyDx6xFAAB6pGAAoAzDx6tEAAABirCAADi6pGB9iIAAkDi6pGADuiyDDvqrCAADuiyDBqrC") (nTree "NHv3_-d__2TPDAAaAjDi6yGADnqxFDVqrCDZqpGAAAnDpqyDADTyyGDnqxFDVqrCAADsqxFADZqpGAASFALXAeDi6xFAAAnDuyhHAADCypGAAC3ZAAABtvCATA2D3ixFAAB1YAnAB10CAB1yCAGATADT6tEDwixFAB1uCABRABlxCAGALTABypGAB1tCA2D3ixFAABtYAAeABtyCAB1wC") (by decide +kernel)
theorem r42 : batch 42 43 := oneBatch 42 (nTree "NHv3_-d__2zPDAAYAejDi6hHABihHADdihHADV6pGBy5BAhDiy4DAAAnDu6xFAADCq4DB6tEAtyDx6xFAABirCAAoAzDx6tEAAAB6pGAADi6pGBj4rynSAAkDi6pGABq4DABq4D") (nTree "NHv3_-d__2zPDAAaAjDi6yGADnqxFDVqrCDZqpGAAAnDpqyDADTyyGDnqxFDVqrCAADsqxFADZqpGAASFALXAeDi6xFAAAnDuyhHAADCypGAAC3ZAAAiB7hn5pfB7jztiRATA2D3ixFAABzymt1dAnAxB90CBzjruiBAB9yCAGATADT6tEDwixFABj010hRABRABtxCAGALTABypGAB9tCA2D3ixFAAB7hn5xhBAeAiBj47k9RBj47khBABj47k9R") (by decide +kernel)
theorem r43 : batch 43 44 := oneBatch 43 (nTree "NHu3_9d_1_vNOHAHApADxiyGAAAFADby0FDf6hHDzihHAADcq0FDPqxFABrzkt_PAAtDx6xFAAAFDUy0FAABqxFAln2D3ypGAAEAB6hHCCRAAAJDSq5BAABrymtpgBAAeADf6hHAGABq5BABz8k-ugBABytEAAjADyytEAAEAB6hHABrymttgBADFq5BA") (nTree "NHu3_9d_1_vNOHAFAntDxyhHAAADf6xFDV6pGAHDPi0FDli4GAABjyur-TABqzEAAeADf6xFADV6pGADPypGBiyGAATDvypGAAHDJqxFAABrnh59PABiyGAATtADvypGAAZABqxFABRAAB6pGAtD0qmGABqxFADlqpGDVqnEA") (by decide +kernel)
theorem r44 : batch 44 45 := oneBatch 44 (nTree "NHu3_8d_13zPDAAYAeADdy4DDf6hHADV6pGDxiyDDoitEAAnDu6xFADk6tEDdy4GAADv6tEADsq4DDdqkHDOytEBqxFAtDx6xFAAADg6pGABq0F") (nTree "NHu3_8d_13zPDAAaAnDpqyDADnqxFDVqrCADdqpGBr4rumSADsqxFADZqpGADaqrCABr4rynSAZAAGALAeDi6tEAABypGA2AB12CABtdAFASAByhHABZAB9wCAALAFAB6xFABRAB1vC") (by decide +kernel)
theorem r45 : batch 45 46 := oneBatch 45 (nTree "NHv3_-d_93zPDAAYAejDi6hHABihHADdihHADV6pGDxiyDDoitEAAhDiy4DAAAnDu6xFAADCq4DB6tEAtDx6xFAADoitEADgirCAAAwDxq4DAAAB6pG") (nTree "NHv3_-d_93zPDAAaAjDi6yGADvynEDVqrCDZqpGAADsqxFADjyhHByyGAzAALTAXeDi6tEAABypGAFAix2AB92CAB1dABl0CABl2CAxB11CB1zCAFASDT6xFAAB9vCABRASATAix2ABl3CAB9dABt0CABt2CAxBl1CBlzCAiBtwCBlwCAALASADTyhHAiBlyCB9xCABZAB1xC") (by decide +kernel)
theorem r46 : batch 46 47 := oneBatch 46 (nTree "NHu3_9d_1__NgDAQAAcAhiDiy4DAAAGADrq4GDsq4DDPqhHAADu6xFDqy4GDzihHAAAeABy0FAAGDkq4GDmq4DAAB6xFAtDx6xFAAADPqxFAwADcq0FABt5GAABrtx0zaAASAXDxiyGAAcDzihHABy4GACCBAABy0F") (nTree "NHu3_9d_1__NgDAdhpAD2qpGAAEADV6pGDji2BADPi0FABiyGAGDV6tEDkypGAADOyhHBi0FAAZeDi6pGAADPypGBqmGLAtD2qmGAACiBDPi0FAADf6xFBjpuy_oBAnDzqyDAAAB17GAASADli4GAByhHAABypGAArADzi0FAAEADaqrCAByhHALAB6xFABjkn5lSAABypG") (by decide +kernel)
theorem r47 : batch 47 48 := oneBatch 47 (nTree "NHu3_8d_1__P1DAQAAcAhiDiy4DAAAjAAnDu6xFDqy4GAADv6tEDsy8EABq4GADj6xFDsiyDDk6tEAAAeABy0FAAGDkq4GDmq4DAAB6xFAADiirCAB6xFAATAXDiinEAAcDzihHABy4GACCBAAA2D2y4GAABy0FABihH") (nTree "NHu3_8d_1__P1DAaArAw3D2qxFAATDgi0FAAAB6xFAAdDdqpGDhi4GAAAB6xFAATA3D3i0FADpypGAADpqmGBqpGAAeAB6xFADjyhHABr80z4lBAALAZeDi6tEAABypGAAxD3iyGAADdqpGBrz0z4lBAEAnAD2qyDABthEABt7GABJAAdAeD2qrCAAAGDkiyGAADOyhHAAALAB6xFAB9_F") (by decide +kernel)
theorem r48 : batch 48 49 := oneBatch 48 (nTree "dHt_-799t-_NIAAnDt60FDp6xFAADr6zEAADPq5BALjDiyyDAAZ5B82CBjhvsX5Bry2n4GBjhvsXAjDi6hHAAZ5B02CBjhvsX5Br42z8CBjhvsX") (nTree "dHt_-799t-_NIAAafADg6mGAADD6zEADN60FADa6xFADjyhHBzmm5hBAARnDtykHADHyhHADDqxFAZv5B80CBj4uj3B5Bs0CBj4uj3Bv5Bjj7ysBBj4uj7B5Bjj7ysBBj4uj7BALeD2qzEAAABymGADDqxFAvlABiyGABtvBADhiyGAADji2BDDi0FABqzEANDryyGADPymGBqpGAFADN60FB6xFABR") (by decide +kernel)
theorem r49 : batch 49 50 := oneBatch 49 (nTree "dHv_-_9__-7NiTAGAJAvDt68EDNqbAADPq5BABibAHANAbA2D2qkHAADhypGABjjrs_RAA3D2yyGAAAAB9PATABrkn5tRABjnx8iRAbADyqhHAASArBr2h2xPBr2h2xPABr2h2xPABrymt1NCBJADyy4GADHyyGAAHAQADe64GAB6hHACBBA3D2yyGAAADhypGBjjrsjBCARCBZADf6hHBy5B") (nTree "dHv_-_9__-7NiTAFAMRfDe60FADjykHAB6pGAALDO6xFAZDg6pGADC68EAADty4GBypGADty4GADV68EAHDO6zEABjnx0nrBAlB7hv4pBB7hn5lBAeDf6xFADV6tEDD6nEDpypGDnqzEAADvypGADjyhHDDyyGABru6h9SAeDf6xFABqzEADWqxFADuibAGDN68EABypGAlBjsj7sRBr4rjlBAGANAvDty4GADV68EDPypGAADPypGDtiyGADV68EB6zEADV6tEDW6nEDpypGDlymGAAaDf6zEAAB6pG") (by decide +kernel)
theorem r50 : batch 50 51 := oneBatch 50 (nTree "dHv_-_9__-9NiTAHKAYAfDe6kHABy2BADey4DB6yGAuDt60FDPi2BADV64GBibAB6zEANAcA3D2ihHAADhymGArBrjrs3RBrjrs3RAA2D2y4GAAAAB9QACCBATABjkn51jBABjkv4pfAcADzikHAARABzhv4hkBABzkv4hgBABj4m5xYGAJADf6yGAB6kHACBJA2D2y4GAAADhymGBrjrs3RCARCBZADe6kHBy2B") (nTree "dHv_-_9__-9NiTAFAMRfDe60FAAB6pGAALDO6xFDnqzEAADVq0FAHDO6zEADlymGBi0FAnDtykHAlv5Bru6h5DBjhvyxT5Brj7m0CBjhvyxTAvBru6h5DBrj7m0CADry4GDhiyGABjy7hlVAeDf6xFADV6tEDD6nEDjyhHBypGAAzADW6mGADuyyGBymGADDyyGAB7hn5pSAeDf6xFADjyhHBqzEAAaDf6zEDg6mGAADuyyGAADN68EAB7hv49kBAGANAvDty4GADV68EDPypGBqmGADPypGDVq0FBqmGADV6tEDW6nEBypGAaDf6zEAAB6pG") (by decide +kernel)
theorem r51 : batch 51 52 := oneBatch 51 (nTree "dHv_-_9__-_NTAAnuDt60FAB6xFAB6xFAAoADr68EDPq5BADiibALMZa5Bs4CBjhn7iK5B03CBjx942IA5Bry2n4GBjhn7iKZa5B83CBj5x8-I5Bk3CBjk30pHA5Bry2n4GBj5x8-IAZa5Bk4CBjhn7iK5Bs3CBjx942IA5Br42z8CBjhn7iKADl6zEA") (nTree "dHv_-_9__-_NTAAZekDi6pGAApDqqrCDuibAAADyq0FDHqnEDNizEAAApAADNy4GAB6xFABqxFAASnDuyhHAADWi2BADIqpGARDC68EAlBr47hpBBr47hpBABypGAATDvypGAADJq0FAADI60FB68EAfDi60FAADlymGDji5BBi0FAaAAfDi6mGAAALDpqmGADNy4GDzi2BADDyyGAB0-BADtiyGAHrDzqxFADPymGBqpGADryyGDPymGBqpGAuv35BlnIB1hFABt-G35BtmIB9gFAB19GA5B9mIBthFAAHDO6zEDnqxFDlqpGAADH6xFAlDtiyGAv5Br4748EBr4744D5Brs7y4DBr4740CAnDtykHAvBr4748EBrs7y4DADry4GBrs7y8DAARFAB60FABRAB6xF") (by decide +kernel)
theorem r52 : batch 52 53 := oneBatch 52 (nTree "dHt__799t2fPDAAYAejDi6hHAADJiyDDPi2BAAhAByyDADj6xFBiyDADp6xFDJiyDDPi2BA") (nTree "dHt__799t2fPDAAaAgjDi6yGAADJqxFADvymGBqpGAfDi6mGAAByyGANFAMARDe60FDtykHADH6xFATB1bB9aADa6xFDpyhHDdq4GBipGAeGAARAZABlvFAB1oFAB1nFABZAARAB1tFAB9mFAGATZAtB15FB12FABRAtBl5FBt2FAB1yFAFAMADa6xFDpyhHAAABlsFAtBt5FBr01xhB") (by decide +kernel)
theorem r53 : batch 53 54 := oneBatch 53 (nTree "dHt_-799t2fPbIAHKADPi2BADYijDDHqrCDrqbAANAcD2ihHAAADhymGAGDkqpGAAB1qEACCBAD2qmGTDvqpGAAB1kEABqpGALOADa6hHDdyyDAACCRABqpGAIAB6hHADhqhHB92F") (nTree "dHt_-799t2fPbIAFARDe60FADH6xFADW6mGATBtbB1aADa6xFADjyhHADDqpGADg6mGAv5B92IB9kF5B1rIB9hFANDc6zEDryyGAAB6nE") (by decide +kernel)
theorem r54 : batch 54 55 := oneBatch 54 (nTree "dHt__799t2_PBAAfADe6kHDa6hHAAnDt60FDp6xFAHDJiyDDPi2BAGABq4DABkhC") (nTree "dHt__799t2_PBAAaAgjDi6yGAAAnDyq4GDpqyDAHDJqxFDZqpGAGALRZiAvz5Bj47poFBj4urkE5Bj80nkEBjkvu8CA5Bj47poFBj4urkEAvBr474oFBr80zkEAvz5Bj47psFBj4uroE5Bj80nsEBjkvugDA5Bj47psFBj4uroEAZvz5Bjs7msFBj4ursE5Bj80noEBj01tgDA5Bjs7msFBj4ursEvz5Bj47pwFBj4urwE5Bj80nwEBjkvukDA5Bj47pwFBj4urwEAZiAvz5Bj47poFBj4urkE5Bj80nkEBjkvu8CA5Bj47poFBj4urkEAvBrs7ysFBr80zoEAvz5Bj47psFBj4uroE5Bj80nsEBjkvugDA5Bj47psFBj4uroEABj4jnZAfDi6mGAADjyhHDDyyGARzBj47poFBj80nkEzBjs7msFBj80noEAMARDe60FDtykHAADa6xFDpyhHAALAGARAZAeiBtvFBlrFAB9tFAB9oFAeB9nFBlnFABZAiBtsFB9pF") (by decide +kernel)
theorem r55 : batch 55 56 := oneBatch 55 (nTree "dHt__699t2_PbIAHNQDSiyDAAAcAhD2ihHAAGARDtq4GAABqhHABymGAAD3ikHAAGDkq4GAABlmCACCBABq4GAKADYinBDvqrCDNqbAAcD3ikHAByyGAD3qyGB1hCALOADe6kHDa6hHDdyyDAACCRARDtq4GAADdqkHBqhHAIDQy2BAABq4G") (nTree "dHt__699t2_PbIAFARDe60FADH6xFDjykHADDi4GADc6yGAz5Bt3IBtlF5B9hIBlgFADa6xFADjyhHADW6yGDDqpGAANDc6zEDryyGAAB6nE") (by decide +kernel)
theorem r56 : batch 56 57 := oneBatch 56 (nTree "dHv__-9__2fPeAAYAejDi6hHAAntDu6xFADk6tEDHyyGDNymGDDikHAAADvqrCDNqbADDieBypGADv6tEADNqbADDieAZ5Brhvj_HBrpusjI5Brhvj7GBrhvjnHADV6pGBy5BAhADfyyDADNy2BDjyyGADDinBDv6tEA5Brj7hlzBBrj7hpzBAAnDu6xFDNymGAB6tEADDiyDDv6tEADNqbBrt8kzGAkDi6pGAAtDu6xFADk6tEABj80zs0BAADvqrCBqbAtyDx6xFAABZADk6tEAADCqrCDDiuCA") (nTree "dHv__-9__2fPeAAZgDi64GAAnDqq4DADWqyDBibADCixFAADuibAAeD2qrCAADDymGADNykHBypGAAaAAjDi6yGAnDpqyDADIq4GADNy4GDuyyGBqxFALDvypGAHDJqxFDIqpGAADNy4G5Bjt001EBjhvyxDADry4GDDqxFA5Bj2hthVBjmus9DAntD2qyDAADHyhHAB60FAMRDT60FAHBjs7m4oBBjr640TADD6nEDdq4GAzBju6k9DBjr64gDADNy4GByyGAMRDT60FADDqpGBr018sVADD6nEDvypGAh56Bjj7ywDBjj7ywDABj4urqCABjj7ywDANADryyGDvypGD2qxFAABjs7m8oBAAMRDT60FAABq4GAB6xF") (by decide +kernel)
theorem r57 : batch 57 58 := oneBatch 57 (nTree "dHu_-99_1_7NyAAZgAiDi64GAAAoDr68EADIy8EBq0FADu6xFDIy4GAAoADwqxFAB68EACBZAB6xFAADf6hHADjypGDPqhHADIy4DDr68EA5Bj8k5xKBj8k51K") (nTree "dHu_-99_1_7NyAAZeADg6pGAAFAGARDT68EAADjy0FDDqxFBzymthBADI60FDO6xFBy0FAxDxy0FAAAB68EAAnDqy0FADOyhHAAANDry4GADPypGDhiyGAABypGAAnuAxDxy0FAAADI60FDnqzEAAALDT6xFAADDi4GB7hv4hBAMRADb60FADO6xFDJy4GDPypGDhiyGAASADDqxFAjv5B13IB1lF5BlsIBtiFv5Bl3IBllF5B9rIBliFAABlyDALDsqzEAABttB") (by decide +kernel)
theorem r58 : batch 58 59 := oneBatch 58 (nTree "dHv_-_9_9_7NyAAZgAiDi64GAoADsq0FADt68EDj6xFDl6zEDPq5BDNqbDXqkHAADu6xFDYihHAAAjDi6hHAAoDr68EAAB6xFAoADwqxFAB68EACBZADx6xFBypGAAjDi6hHADPqhHADrqbDjypGBytEADjypGDPqhHADIy4DDrqkHA5Bj8k5xKBj8k51K") (nTree "dHv_-_9_9_7NyAAZekDi6pGADlynEADty0FDsqxFDPi0FADByhHABj0l2lBAAnxDxy0FAAAB68EAALDsqzEADNy4GDDyyGAB6xFABy4GAAafADg6mGAGARDT68EADjy0FDDqxFBtxBADD6zEDjy0FAwBzymtpBBzyuslBABy0FAASAByhHABypGADxynEDIqpGADhi4GADC68EABr4rjlBAAaAAfDi6mGADlynEADty0FDsqxFDPi0FAByhHApAALDT6xFADtiyGDDi4GBl1DADD6zEDty4GAlB7hv4pBB7hn5lBAAXDNy4GAABtyDAAMADN60FDO6xFDnqzEAADjy0FB1tB") (by decide +kernel)
theorem r59 : batch 59 60 := oneBatch 59 (nTree "9-f__77_39vNUJAEAZAguD264DAAODe64GABy5BADSqtBDkqhHBqxFAAODe64GABy5BAwD2q0FAADPqhHAAhADkqkHDl6jDDoqnBAAATDkqhHADDi2BBqxFAB6zEAvD26jDAADuiyGBynBAADwi0FABixFAAbAhD2qkHAADeq8EDuypGADPqhHABjyjnnRADwynEABiyG") (nTree "9-f__77_39vNUJAFAMXfADe60FADH6xFDqykHABysDABykHAfDmq8EADY6yDAD0qmGAAEDG6kHDFyxFAABryu4lBAAGAHABjhv4_mBABj744kRABjry8kRADpqyGADA6kHDf6xFAAAQAWDa6hHADL6kHByxFADW6mGDkytEAD1iyDABjzk5lBAPABy0FABJ") (by decide +kernel)
theorem r60 : batch 60 61 := oneBatch 60 (nTree "9-b__77_39vNWQAEAOApAvDu6zEABynBADwynBDZi5BAMQVAYABjyurmmBABjyurqmBABjymtnBAYABjmur0oBABjmur8oBAQYABjnk70oBABjnk78oBYABjhvs5TABjhvs9TAuAAZAAgD264DADeq8EDhqtBAADhypGAALPBrzk7mmBBryuu0oBPBrzk-0oBBrkv45TAABzryngnBAAZADc64GDhy5BALPBrzk7qmBBryuu8oBPBrzk-8oBBrkv49TAABz0tu0aAZAguD264DAAABqtBADa6jDANAkAoBj-wnurBBj-wnurBABj2h2rSAoBjrqs5fBjrqs5fAAeDiqtBAADDi2BAACDZADqi2BDr6jDAANASDuiyGADeynEAAchAqBju6murBBju6murBABjyjnrSAqBju6mqrBBju6mqrBAhAABjhnthnBAABjui7iPASADuypGDeynEcqBjuit5fBjuit5fqBjjj59PBjjj59PABj-4k1a") (nTree "9-b__77_39vNWQAEAPfADg6mGAAFAqDsy4DAABzr6yinBAADY6yDAeuBrym-kmBBrzsr2oBuBrym72oBBrknt7TADsy4DAAAkD3i2BAAADmy4DDHqyGAAAQADRytEDHypGAHAv0Bj74msrBBj74morB0Bj74msrBBj74morBABjnhnpSAALADY6yDDmysDAeuBrym-omBBrzsr-oBuBrym7-oBBrknt_TAABz0l72aAGATADvypGAFAADmy4DDYqyGABryu4lBADd6jDDsy4DBzh30hPABqmGAMAB6nEABqyG") (by decide +kernel)
theorem r61 : batch 61 62 := oneBatch 61 (nTree "9-f___7_39vNUJAEAZAguD264DAARDeq8EADRy5BDuypGAADSqtBDkqhHBqxFAAqwD2q0FAADPqhHDOi4GAADK68EDOieB6sDAfADk6sDDl6jDDoqnBAAAODk68EADu6zEBytBABi2BAvD26jDAADuiyGDRytBBynBAADwi0FABixFAAbAhD2qkHAADeq8EDuypGADPqhHBytEADwynEABiyG") (nTree "9-f___7_39vNUJAFAMXfiDi60FADqykHDmysDAByhHADqykHADmysDDHyhHAAAxDxykHAAADM6hHB6xFAfDmq8EADYqyGAD0qmGADL6sDAADQ6yDDmysDBqyGADpqyGADA6kHDf6xFAAAQAWeDi6hHAByxFAByxFADkytEDWi2BADa6tEDd6uCD1iyDAAwAD0qtEABJAAB6kH") (by decide +kernel)
theorem r62 : batch 62 63 := oneBatch 62 (nTree "9-b___7_3_vNdBAMXAYfiDiy0FAnDqykHADHyhHDDiyGDwynEAADwytBADr68EADZi5BAQBjym7yIBjmurgHAAnDqykHADHyhHDDiyGAAADr6sDADwynBDDi5BAADHyxFADe64GDM6hHDhy5BDjykHDwytBAAAuxDxykHAAADc64GDhy5BADoqnBAABrzssnBADk68EDM6xFDHyhHDQ6zEDDiyGAAIAVADk68EDmytBAAZABi5BAB6sDAbADui4GDeqzEDfi8EAABRAAvyDxiyGAABitBAABitBADwi2BDZi5BADj60FADi6kHAQBjnk7gHBjhvspD") (nTree "9-b___7_3_vNdBALUAcjDi6yDAAnDzqyGAADIqtEDMisDAAqDCy4DAv0Bjjj2tRBryrytR0Bjjj2tRBzkn55TABypGADIysDDMytEDCypGADrqhHBqxFADjqyGADIysDDvytEADCy4DBqhHAAVDmysDAD0qmGADJqkHAAeuB1uBBrzsr6oBuBrym76oBBrknt3TAD0qtEADL6sDBqkHAAcHANDzqhHADM6jDDIqtEAGDX6sDDV6tEAAB74zzoBADWqtEBisDAAYDbq8EDfitBAAABqkHAAaAD0qtEADJqkHDmq8EAADJ6sDDP6tEAAAgDyq0FAADRysDDLy4DAHDY6jDDW6nEAAlBjnhntRBr2pjtRADD6nEDRysDDLy4DADyqkHAlBjnhntRBz5xzkB") (by decide +kernel)
theorem r63 : batch 63 64 := oneBatch 63 (nTree "9-b___7_39vNgdAHAKAdAgDqi5BADaqnBDYitBADK64GDwieDk6sDBypGABqnBAAfDritBADwi2BAAMQVYAjmB12HBjym7yIAB0tCAB1uGAYABsuCAB8tBAYAmBl2HBjmurgHABluGAQYAjmBt2HBjnk7gHABstCABtuGAYAmB91HBjhvspDAB9tGADr6jDADwi2BAAQBkuCB8tCASAjDwi8EADXypGDZi4GABiyGADXypGDwynEDZi4GABiyGACCBA0AAmBt4GB91GAABltGAEAYADb6sDADV64DBytEADR68EACBJCCRADhypGBytE") (nTree "9-b___7_39vNgdAGALoDpqmGAAQDfitBADJ6sDDP6tEAADJ6sDB6tEAAUDi6uCADJy4DDWi2BBiyDAAMaDbqtEAADJ6sDDP6tEAAB6sDAAPDtiyDAB6sDADRysDAHDY6jDDW6nEAADUq8EAAHAMDbqtEADM6jDADti2BAB1rHAQDfisDADpqyGAABtrHAAUDi6yDABqyGAB74zzoBAAYADbq8EDpqyGDfitBDti2BAADQ6yDDRysDA") (by decide +kernel)
theorem r64 : batch 64 65 := oneBatch 64 (nTree "9-f___7__9vNBAAVZAgiDi64GAqDpq2BAB68EADqynBDrqnBBqzEAlDiy5BAADq64DDp6yDAAeADhy5BDoqnBADyqkHAB68EADuypGDtymGAAvxDx68EAADf6yGDby2BAAA0DxytBAADb6sDB6jDAA0Dzi0FDfi8EAADzixFAAB6yGAUAaDc6yGADl6zEADhqtBDU6sDBqkHADhy2BDr6zEDwynBAAZADmq2BDoqnBDkqyGAAB6sD") (nTree "9-f___7__9vNBAAPWYAfiDi6kHAuDty0FADMyxFDHyhHDIq8EAADMyxFDHyhHDmq8EAAAuDxy0FAADM6hHDH6xFDW6mGDmiyDAAAQjDi6hHAADmysDByxFAB6mGAxDxy0FADgi2BAAQeDi6hHAAByxFADTymGAB6yDAuAANQwDxyyDAAcDf6jDAADC6sDAACiRAAVUB9MB9JABlHAADIqtEAUDi6yDAAqDty4DAAB9yGADC6sDAALAADi6tEDxymGAADg6mGABlEAAUkDi6mGABysDABZABysDAUAaDb6mGADH6xFDtykHDkitBAAAoDpytEAB6tELDa6tEDd6uCAADqykHBysDAYADmq8EDYqyGDkitBDWi2BAAABqmGAMXYAfDi60FADqykHDmysDDMitBAADxykHADMitBAAuAAVwDxysDADHqmGAaDb6nEAABtpGAAABlFADH6tEB6nEABysDADmysDDpqmGAALAjDi6yDADpqmGDMisDAADa6tEDxyyDDpqyGAABytE") (by decide +kernel)
theorem r65 : batch 65 66 := oneBatch 65 (nTree "9-b___7___vNdBAMXAYfiDiy0FAnuDtykHADHyhHDEytBDXypGBytEADHyhHDDiyGDwynEAAAqADr68EDwytBAADZi5BAQBjym7yIBjmurgHAB6zEAALjDiyxFAAnDqykHDpyhHAADG68EDF6zEDDiyGBytBADcq2BADM6hHDRy5BBqtBADHyxFADe64GDM6hHB6yGAAuxDxykHAAPZADc64GDhy5BDoqnBAALBrzsryIBrzk-gHAB6yGADc64GDhy5BDoqnBALBryuugHBrkv4pDAADc64DADhqtBDM6xFDHyhHDl6zEDRytBDnynBDoqnBAADM6xFDHyhHDQ6zEDDiyGAAIAVAZDe64GADW6yGBy5BADf6yGDby2BDt68EDpytBAAZADmq2BBi5BAB6sDAbADtqyGDui4GDeqzEDfi8EAABRAAvyDxiyGAADhy2BBitBAABitBADwi2BDZi5BADj60FADi6kHAQBjnk7gHBjhvspD") (nTree "9-b___7___vNdBALUcjDi6yDAAntDzqyGAADMyyDDIymGAAGDkypGABy4DAvx0Bjjj2tRBryrytRABryrytRx0Bjjj2tRBzhntlUABzxtstUADIysDADzqhHDMisDADCy4DA0Bjjj2tRBzhnttUAAMqDtysDDyq8EAADDymGAADMyyDDrqhHDWqxFBikHAnDpqyGADIysDAByyDAANDrqhHDcqxFAAB6mGAAaAD0qtEADJqkHDmq8EAAeuB9uBBrzsr6oBuBrym76oBBrknt3TADL6uCDxyuCAB6tEAAcnDzqyGAADIqtEDMisDAqDCy4DAv0Bjjj2tRBryrytR0Bjjj2tRBz55k1CAB6sDAMDbq8EABysDADCy4DDMyyDDrqhHABqxFAAoD0qmGADJqkHAADgiyDAAAgDyq0FAADLiyDAmVDxysDAHADYqhHDWqxFAAfjlBjnhntRBr2pjtRABr2pjtRAlBjnhntRB7kn5tUAHDY6jDDW6nEDnyyDDlymGAAlBjnhntRBr2pjtRABysDADD6nEADL6mGDyqkHAVDxysDjlBjnhntRB7kn5lUAB70t4tUAlBjnhntRBz55yoB") (by decide +kernel)
theorem r66 : batch 66 67 := oneBatch 66 (nTree "9-b___7__9vNdBAIAVZAgiDi64GAAqDpq2BAB68EADqynBDrqnBBqzEADq64DADk68EB6zEADhy5BDoqnBAAxDx68EADU6sDAABytBAUfDiy2BADtymGADr6zEBytBAB6yGADr68EDwytBD3ymGAAUAAaDc6yGADl6zEADhqtBDU6sDAADhy2BDr6zEDwynBAAAZADmq2BBi5BAB6sDAbAlyD3ypGAAABq8EAAcxD3ymGAAABq8Eq0D3ytEAAABq8EADeynEBqyGAAiDiq8EAADDiyGAACDRD3ymGA") (nTree "9-b___7__9vNdBALUcjDi6yDAAnADpqyGADIysDADMitBADCy4DBi2BAAoDpypGAAADMyyDDIymGBjri57fADpqyGADIysDAByyDAAaADmq8ED0qtEAEANAB6sDAeuBrym-omBBrzsr-oBuBrym7-oBBrknt_TAB6sDADL6uCDxyuCAB6tEAAcnDzqyGAAABqmGAAoD0qmGAADJ6sDDmysDAADgiyDAAAVxDxysDAADLiyDAHAcDf6jDAB6nEAaDb6nEAABjuq47fAADbq8EDfitBAADi6sDABq8EAAPDe6sDDty4DAAHDY6jDDW6nEDnyyDDlymGAADUq8EA") (by decide +kernel)
theorem r67 : batch 67 68 := oneBatch 67 (nTree "9-f___7-f_7LCBANXgiDiq8EAsD0qzEADuiyGDsixFAAAB68EADyq0FDtqyGAAqAD2q0FAADkqyGAB6yGAAuD264DAAB6yGAAHADuiyGADk68EDa6rCDeqzEBi8EAVDt68EDp6tEAADp6xFAAPYB8BBkBYB0BB780x9CAVADey4DDtysDAADyq0FDnyrCAAlAyD0i4GDeyrCADjypGDMi4DAB6yGAAAADk68EDy64DAAAViDiy4DAABysDADjyhHByjD") (nTree "9-f___7-f_7LCBAMXYfAiDi60FAqDyitEADPypGDYqyGDLiyDAAADPymGDYqhHAoDyqsDAABjnsroJAqDsq8EAAABy0FAALAAeDi6xFAABitEAC3ZAAAQAiB9vDBtuDAB9sDAALATkDi6tEADkypGDYqyGBixFADty0FDkypGDdqyGAAcADdqyGDtimGAB6mGADL6sDAAPWDi6sDABy0FAABttDTAAHDi6jDDlymGAAAVgBkDBsBgB8CB7kn5xCAAkDyixFADYqyGDLiyDAB6hHAB6sDALAUjDi6yDADjqyGBqhHADjqyGDrqhHADa6tEDL6mGBixFAB6sDAzDzikHAABB") (by decide +kernel)
theorem r68 : batch 68 69 := oneBatch 68 (nTree "9-f_3_7_f_7LYPFALUhjDiyyDAqDtyuCAByhHADuyjDAD0qmGEDG68EAABj5546DArDsyjDADjyhHBiyGADpqmGABysDAArAyDxyjDD0i4GDeyrCAADmysDADeq8EDUyxFBqtEAkDyqxFADR64GBq8EABq8EAAXADk68EADc64GDgqtEDuyhHAADmyuCADV64DDZqmGBypGAkA0ADyqxFDtyuCAAADcq8EDRy4DADA6zEBiyGAMADtysDDyq0FAAB64GAQADZi4DACABAWAfAmB91IBl1IAB11DAABtpHAAZADy64DDa6rCDdipGAAB9gG") (nTree "9-f_3_7_f_7LYPHAlAzDzikHADMisDAAADzi0FACiBAAFAGAiB1xDB1wDAB9wDABlxDAAMuADUq8EDWqtEAADMyuCAAvADLy4DDMyyDAABqyGAAPWAhiDi6sDADty4DDyihHAAqDsy4DAADTypGBqyGADty4DDpypGDyihHAAAUADb6mGABZADUq8EBqyDAAVDpytEADhihHAADU60FDpyxFADhihHA") (by decide +kernel)
theorem r69 : batch 69 70 := oneBatch 69 (nTree "9-ff3_7_393LUSAEAZAgADq64DADk6sDDa6jDADJqsDAFDKy4DAABqxFAATDmqxFABqhHADui4DDeqjDAB6pGAfAvD26sDAAAFDNynEAAB6nEADl6jDABZAAGADdqkHADPqtEByjDCDRAwDuyjDABytEADYihHBytE") (nTree "9-ff3_7_393LUSAEAQAeDi6hHADuyxFBqyDADuyxFADLy0FDkytEAAAuxDxy0FAADB60FAAAXiDi60FAABysDADmysDBimGAAcAlADtimGAB60FAAiDi60FAABykHAByhH") (by decide +kernel)
theorem r70 : batch 70 71 := oneBatch 70 (nTree "9-bf3_7_3_3LJIAFAYiDiy0FAAqDyytEADnynEADHyhHADL60FB1oHADuyhHDVqnEDzynEAAALjDiyxFAADjyhHAByjDAAnDq60FADk6sDB6jDAvD26sDAAB6nEAAVbADiy4DADq64DDuypGAADq60FDuyhHAADL60FDHyhHAgD264DAADhypGDnyrCAAdAu4D2ipGAABqtEAABi4DACABADi6kHDq60FAB6sD") (nTree "9-bf3_7_3_3LJIAHAQADi6jDADzqhHDsqtEDvisDAEAFAGABt8GABs8BAB97GAABl8GAAvD2qhHAABikHAVqAAxDxysDAADcq0FBihHAAoABypGABZAAlD3imGAADHypGDcqyDA") (by decide +kernel)
theorem r71 : batch 71 72 := oneBatch 71 (nTree "9-bf3_7_393LDAAPUAuDv6nEADZi4DAAeAB6sDADsyjDAVB1xGBzk3n8eAADk6sDDa6jDAAFDKy4DAANDSqsDAABjrqsphBAAYAvD26jDAADfytEBynEAB6rCAeu4D26rCAAADR6pGADHqtEAYADhypGDwytEByrCAABz42z0RAAvD26sDAADM6pGAAAAwDuyjDADmytEBynEADRy4DDc64DDb6sDBipG") (nTree "9-bf3_7_393LDAAQAcAz5D3isDAAANDS6jDAADkytEDjqyDBqtEADsqtEADi6jDAFAnDzqyDAAABzr6yinBABqyDAAgADpqyDAAGABjrynksBABrk_hnQABytEAgAANAqwxDxy4DAAAABruyzksBADkypGAFDNimGAAeBjnkt1RBjnkt1RAAoABypGAAAB9kGALAFADmysDBimGABJABtxGAAqAAMADtimGABjh3xnQABRAAB1oD") (by decide +kernel)
theorem r72 : batch 72 73 := oneBatch 72 (nTree "9-f___7u_93LLIAFAVqADxysDAAEAbAhDey4DADM6pGB64DADyq0FDl6rCDoqnEAAnDz6yDAAABitEABq0FAAiDiy4DADuypGDPqhHDYymGBynEAAlADM6pGDuypGDPqhHDYymGAADl6nEDc64DAAAUADl6nEAADV64DDp6yDAAZDl6rCAB64DAB6yDAEAuDx6nEADa6jDAB64DAAtDx6tEAADPikHBisDCCBADxiuCADdipGBqnE") (nTree "9-f___7u_93LLIAEAWnAuDxy0FADbqsDADM6hHADB6xFAAAiDi6kHABqsDAAvD2qsDAAB6mGAAGANDxy4DADd6sDDgiyDAB9oGADxypGBqmGAcAB6yDABRAYADbqsDAAFADH6xFAHAAiyBk2CB0zCyBk1CBkzCAABsCAGAB6tEAB01CAAGDZiyDAAB6yDAkqA5D3iyDAAB6uCADU60FB6sDAALADxy4DDdqmGAFAB60FABtoGAB60F") (by decide +kernel)
theorem r73 : batch 73 74 := oneBatch 73 (nTree "9-b___7u__3LJHAFAnyDxyhHAAbDyypGADoqnEDYymGDnynEAADz6yDADIitEDMisDAB96GAAMxDxykHAAAEABy4DABy0FAAlADL60FDk6tEBymGAADa6pGB64DAAMVDxysDAADa6jDDeynEAADey0FDa6hHByjDAUDxyjDADa6jDDeynEAADMiyDAGAvD26jDAADwynEByrCAB6jDAesAA4D2qnEAABimGACAJADi6hHDx6xFAAADoqjDADx60FDc64DA") (nTree "9-b___7u__3LJHAGAPADxy4DADdqmGDgiyDADyq0FAEAFAHAB9jHABk_BAB9iHAABtjHAAeDi6tEABq0FAAgD2q0FAABitEAUcAjDi6yDADzqhHDUitEAADI6nEBqhHAaAB6nEABRAAj0D3itEAAAB6nEADI6nEBqsD") (by decide +kernel)
theorem r74 : batch 74 75 := oneBatch 74 (nTree "9-b___7u_93LJHAHAQyDxiyDAAdDgi4DADaqnEBqjDADfisDAB6yDAAMxDxysDAAAEABy4DABitEAAi0D3ynEAAADV64DDW6yDDa6jDAAB6pGAAMuDximGADbitEADV64DB6yDADc6yDBitEAUDxyjDAAZDa6rCAB64DAnDz6yDAABjkv49SAZA4D26rCAA5D3yrCAAABzp2z8RAB6yDAAFAVxDxysDADjypGAABypGABypGCAJAgD264DAAB6pG") (nTree "9-b___7u_93LJHAGAPADxy4DADdqmGDgiyDAEAYDyqsDAAAB7kn5tnBAFABitEABjnktlQAAeDi6tEAABitEAAj0D3itEAAAB6yDAADI6nEABr-4yspBAUcAjDi6yDADUitEAADI6nEAAB6mGAaAB6nEABRAAj0D3itEAAAB6nEADI6nEBqsD") (by decide +kernel)
theorem r75 : batch 75 76 := oneBatch 75 (nTree "9-b___7u__7LJHAFAnyDxyhHAAbDyypGADcq8EDoqnEBqyGAAaDc6yDAAB6hHAAMxDxysDAADWitEAB64GAAaDc6yDADU6hHB6pGAeDi6hHDr6jDAB6tEAB64GAAMVDxysDAADa6jDAB64GADa6hHDr6zEByjDAvDx68EDa6jDAB64GADQyjDDMiyDADV64GABi8EAesAA4D2qnEAADMiyDAAABqjDACAJADi6hHDx6xFDc6yDAAADoqjDADc64DA") (nTree "9-b___7u__7LJHAGAPADxy4DADgiyDADd6sDDyihHAEAFAHABlkHAB9hHABljHAAB1jHAAeDi6tEABixFAA0D3ixFAAAB6yDAUcAjDi6yDADjqyGDrqhHDUitEDWi0FAADI6nEDjqyGDrqhHBi0FAaAB6nEABRAAMfD2q8EAADM6jDBitEADrqsDDjqyGDfitEABi0F") (by decide +kernel)
theorem r76 : batch 76 77 := oneBatch 76 (nTree "9-b_3_7v__7LDAAOAUvyDx6zEAAYDa6jDAB64GADc6yGD0i8EDmyuCDMisDAAAYDa6jDAB64GAgDi6yGADk68EDV64DD0i8EDmyuCBisDADIy4DDHyyDB6pGAAaADi6yGADV6rCBi8EAAiDi64GAADIysDDHyjDDj64DB6rCAVADr68EADV64GADM6hHByxFADU6jDD0i8EDXyrCDZi4DDYisDAAev3D26jDAAADS6hHDV6pGAAAGDXqjDAADMisDAAA5D3qjDAADc64DBipG") (nTree "9-b_3_7v__7LDAAPAQAVtDxytEADb6mGDPi0FAAfDi6mGADUqsDDJqxFDPi0FAAAB6jDAAUDi6mGAADjqyDDJqxFD0quCDPi0FABqsDAAGAqwDxy4DAADd6sDDyqsDAB1iHAAB6sDADxypGDhihHAAYABqsDABRANAchDi6jDADsyyDBqhHAByyDADi6nEDsyyDBi0FAMAFAYAqDyq8EAAABlmHAB1zDABJABt7H") (by decide +kernel)
theorem r77 : batch 77 78 := oneBatch 77 (nTree "9-b_3_7u__7LcJAGARAiDiq8EAAsD0qzEADuiyGDLqjDDYisDAADyypGAB68EAlAD0qyGAADui4DDYisDAEDF6hHDE6pGDG68EAABysDAAEADr68EDIysDDHyjDDj64DB6rCAAesAA4D2qnEAADM6pGAAABi4DACAJADi6hHDy64DAABr74mosBADG64DAAASA0D3i8EAAAEDF6hHAABz7wnmgBACABDvisDA") (nTree "9-b_3_7u__7LcJAGAPAhiDi6sDADyihHADsy4DDHypGAAAlD3ihHAAAqDsy4DAAAADxy4DDyihHAEAaDg6mGAAABrm-kjnBAAHAB6nEABjnhnlQAAHAchDi6jDABqhHAB6nEADi6nEBi0FAFAYfABq8EABZAADdqyGAVBj7g70RBj7g70RAB1gGAAMfDi6nEABi0FAB6jDADi6jDDzi0FA") (by decide +kernel)
theorem r78 : batch 78 79 := oneBatch 78 (nTree "9-f___7u_9_LLIAEAOAVvDx68EAAZAD0qyGADe64GDf6yGDj64DDJq0FDPqhHAAnDzymGAAB6yGAAqABysDADhypGDeyrCAAUADl6nEADc6yGAALADhypGAAABkCAbDnyrCAB64DAB6yDAuDx6nEADa6jDAB64DAAtDx6tEAADPikHBisDATlADyqhHADNqyGDoqjDAAAHDlimGAABq8EAwDxiuCADyq0FDzixFD0itEBi4DADYihHD0ipGDui4DDeqjDA") (nTree "9-f___7u_9_LLIAEAWnAuDxy0FADbqsDADM6hHDBqyGAAAiDi6kHABqsDAAvD2qsDAACiBADM6hHDW6mGAAAGANDxy4DADd6sDDgiyDABlpGADxypGADg6tEBqmGAcAB6yDABRAUAaDb6mGAGADH6tEAHAAiy4Bs2CBkd4B8zCBjzsu6Gy4Bs1CB8c4BszCBj8sy_CAAB0CAFAB6xFAB81CAALDa6tEDd6uCDpypGAAADe60FBqsDAAYDyqsDAAABqmGAkqA5D3iyDAAB6uCADU60FB6sDAAhiDi6sDAABy4DADxy4DAFAB60FAB1oG") (by decide +kernel)
theorem r79 : batch 79 80 := oneBatch 79 (nTree "9-ff__7-_9_LIHAGAo4D2qmGAATDvqhHADNqyGADJqsDB6pGADeq8EDuiyGDtqyGAAAN2D2qkHAAAEADR64GDQ6yGAABqsDAAlADU6sDDj6yDBqhHAADR64GDQ6yGAAANgD2q0FAADQ6nEDeqjDAADeqsDDQ6mGB6jDAuD264DADQ6nEDeqjDAADW6yDDa6jDADK64GABi4DAUrAyDxyjDADzihHABitEAABynEACARADi6mGD26uCAADnynEADR68ED26sDA") (nTree "9-ff__7-_9_LIHAFAYAD2q8EAADfitEDtimGADT60FAEAGAHAB9pEAB9lEAB1oEABtpEAAUDi6yDABysDAAVDxysDAABiuCANQAWDi6jDADLy4DDvisDAADa6tEDW6nEDkypGDqymGBiyDAAPADa6tEB6nEABJAekDi6tEADLiyDAABisDAADgiyDABisD") (by decide +kernel)
theorem r80 : batch 80 81 := oneBatch 80 (nTree "9-ff__7u_9_LIHAHAa4D2itEAATDgi0FADOi8EADJiyDB6tEADeq8EDuiyGDfi8EAAAN2D2q0FAAAEADR64GDQ6yGAABiyDAAi5D3qjDAAADQ6nEAB64GAB6yGAANvD2ihHAADR6pGDui4DAADuiyDDR6tEDV64DDZipGAAuD264DADR6pGDui4DAADa6jDADK64GAB6tEAAVbAiDiy4DADyq0FABqyGABypGACARADx68EADf6yGDj6yDAADXypGADQ6yGD26yDA") (nTree "9-ff__7u_9_LIHAFAYAD2q8EAADfitEADT60FAEAPDty0FAAABtkEAGABy4DABlkEAAUDi6yDAADJy4DDPypGBiyDAANWDxy4DAABiyDADg6tEBypGANQAWDi6jDADLy4DDPypGAADa6tEDW6nEBypGAAPADa6tEB6nEABJAekDi6tEABypGADxypGAAB6hHADxypGADgiyDABsqC") (by decide +kernel)
theorem r81 : batch 81 82 := oneBatch 81 (nTree "9-ff__7_39_NBAAVZAgiDi64GAAoDr68EADwqzEADHyjDDMiyDDyq0FBi5BADu6zEDwytBDq64DDU6jDD1qnBAAlDiy5BAADmytBDq64DAB68EAeADhy5BABy4DADk68EDuypGABytBAvxDx68EAAADb6sDDl6jDAAA0Dzi0FDfi8EAADQyjDDMiyDDzixFAAUApDr6zEADHyjDBiyDAA0AD3ytEAABq8EAB6sDAZADoqzEAB64DAB6sD") (nTree "9-ff__7_39_NBAAMAXYAiDi60FADqykHDWqyDDHqyGABysDADqykHADmysDDHyhHAALUDi6yDADsysDDMytEABypGAATDg6tEABZAB6jDADRysDADD6jDDLy4DAAUADf6yDDmysDAByxFAYABq8EADDqtEAAPWnAxDxy0FAAADM6hHB6xFAAoADvytEABRAADP6tEBllGADkytEAB6tEAQDvytEAAB6xF") (by decide +kernel)
theorem r82 : batch 82 83 := oneBatch 82 (nTree "9-bf__7_39_NDBANAvyDxiyGAAdDhi4GADcq8EDIy4DBqsDAB6jDAAKA0Dxi2BAADb6sDDa6jDAAq0D3ytEAAABq8EADeynEBi8EAAuADwi2BADHyjDDMiyDDZi5BAAADV64GDXy4DDfytEBynEAy4D3i4GAAAB64GADeqzEDWi8EADEy5BDk68EBie") (nTree "9-bf__7_39_NDBALUAcAjDi6yDAAqDsysDADMisDAAGDkypGDZiyDAABqyDABypGAD2qyGADmysDAAEDEytEDLi2BAAAB6tEAAGAPDmy4DADvypGAAEDFqyDAABrmmthBABypGAEAQDvytEABRABqyDAB1kFAAMAawAD0qtEAADJ6jDBq8EAAB6nEAwD2q8EAAB6jDAGADg6tEAABlqBADMitBB7szngBAMAQjDi6jDABysDAD2q8EADg6nEDtysDAADi6nED2qtEAAPADtiyDABBABqyD") (by decide +kernel)
theorem r83 : batch 83 84 := oneBatch 83 (nTree "9-ff__7-_9_NUJAEAZAguD264DAAOAVDe64GDhy5BDwytBAADeq8EDW6yGDhy2BDl6zEDnyjDAAQDui4DAABqsDAAvD2ihHAAADMi4DADe64GB6yGAfADk6sDDl6jDAATDkqhHABqjDADuiyGBytBAvD26jDAADwi0FADQy2BDR68EBiyGAADwi0FADMiyDDp6yDBixFAAbAhD2qkHADey4DADuypGDPqhHBqyGADeq8EDDiyGByjDAD2ixFDwynEABiyG") (nTree "9-ff__7-_9_NUJAFAMAXiDi60FAuDtykHADHyhHDsq8EAADHyhHDmq8EAAAuDxykHADmq8EDHqyGAAALABysDACiBADM6hHDWi2BAAD2q8EAADf6yDDtysDAEAGAHABlqEABlmEAB9oEAB1pEAeDi6xFAADuyhHADLy0FDkitBAAAQAWeDi6hHADkitBADqy0FBy4DAADxy4DADkitBADWi2BD1iyDAB6jDADkitBDWi2BADa6tEDqymGD1iyDABjzk5lBATAB6nEABJ") (by decide +kernel)
theorem r84 : batch 84 85 := oneBatch 84 (nTree "9-bf__7-___NDCAKAgu5D2i5BAAQDui4DADe64GDk68EDBytBBieADhqtBDwi2BDeqjDAAAn2D264DAAAPDS6kHAAB64GADr6sDDNqyGDOi4GAAAOAiDi64GADM6xFDHyhHB6zEAlDiy5BD3ypGAAB68EADS6xFDW6yDDa6jDD1q2BAAAeADhqtBD1qnBAADwi2BDLqjDAB68EAkAyD1i4DADOi4GAADiqsDDxiyDAABi8EAARAiDiq8EAADHyhHBiyGABqsD") (nTree "9-bf__7-___NDCALANAg2D2q0FADg6tEAAkDi6tEADLy4DBypGABy4DAAeDi6tEAADkypGDIymGDwixFDYikHABy4DAFAY2D2q8EAADf6yDDtysDABlpEAVDxysDAABqyGAD2qyGADQ6yDAAPABiyDABJATAQjDi6jDABymGAkDi6nED3i0FAABqhHADi6nEDzi0FABymGAQAEAYAoDyitBAAAB9nHAB9-GABBABlsB") (by decide +kernel)
theorem r85 : batch 85 86 := oneBatch 85 (nTree "9-bf__7-_9_NCBANAgiDiq8EAAoDtqyGADEytBBypGADu6zED1qnBDwqzEAAJAlDiqtBAADq64DDp6yDAAlADuypGBqyGADDiyGDnyjDAAAeADhqtBADRy4DDLqsDDoqnBADU6sDAADwytBDuypGAAy4D3i4GAAAB64GADEynBDkqyGDeqzEDWi8EA") (nTree "9-bf__7-_9_NCBALAMAVxDxysDADf6yDADa6tEDD6nEBq8EAD2qyGADf6yDAEATDT6tEAABjhv4jnBAAB6tEAAUDi6yDAAD1iyDADUq8EDjqyGAAeADg6tEAAEAxDxy4DAABrp-puiBABy4DADkypGABy4DAMAHAQjDi6jDABymGAkDi6nEAAAABrt84uiBADi6nEABymGAAEAYADfitBADLi2BgBjnhnlSBjnhnlSABZABjnhn5QAQAEAYABitBABzy-yqYABBABzy74qY") (by decide +kernel)
theorem r86 : batch 86 87 := oneBatch 86 (nTree "9-f___7u_9_PLIAEAOAVvDx68EAAZAgDe64GDhqeD1q2BAADey4DDM6pGDhy5BDl6rCDoqnEAAhADby2BAB6yGADW6yGDU6jDAAAqABysDADhypGDeyrCAAUADl6nEADc6yGDhy2BAABruynw0BAZADyq0FD1q2BD0qyGAAB6yDAuDx6nEADa6jDAB64DAAtDx6tEAADPikHBisDATl2D3qhHAADdy4DABq8EAADxiuCADdipGBqnEAAiDiy4DAABysDAwDxiuCADyq0FDzixFD0itED1i4DAADYihHD0ipGABq8E") (nTree "9-f___7u_9_PLIAEAWnAuDxy0FADbqsDADM6hHDBqyGDgi2BAAAiDi6kHABqsDAAvD2qsDAACiBADM6hHDW6mGAAAGANDxy4DADd6sDDgiyDAB7kn5lnBADxypGADg6tEBqmGAcAB6yDABRAUAaDb6mGAD3itBAGADH6tEAAB78sylnBAFAB6xFAB788poPAALDa6tEDd6uCDpypGAAADe60FBqsDAAYDyqsDAAABqmGAkqA5D3iyDADd6uCADP6tEBy4DADi6uCADJy4DDPypGBqmGADU60FB6sDAAhiDi6sDAABy4DADxy4DAFAB60FAB7k_kpP") (by decide +kernel)
theorem r87 : batch 87 88 := oneBatch 87 (nTree "9-f_3_7v_9_PUPAEAZAguD264DAWDhqtBADJq8EDHqtEDmqxFDoqzEAADK6yGB6pGAAOAiDi64GAB6zEAlDiy5BD3ypGAAB68EAD3qxFADa6pGDpq2BDritBAAAeADR6pGDhqtBDl6jDADHyyDBytEAoDvqhHAAB6zEAvD26jDADQ6nEAB68EAA0D3i0FADqi2BAADYikHAAAbAlD3qhHAAALADTqtEDsyjDAADJq8EDIy4DAAjADmytEBynEADIysDDJq0FAA0D3ytEAAAByyD") (nTree "9-f_3_7v_9_PUPAEAfoAvD2qsDADSy0FAB6mGAAiDi6kHABy0FAAuDxy0FAACiBADM6hHDW6mGAAAyDxyxFAACiJDa6hHDcqyDAAAgADS6hHDpqyDAD3itBAFAGAHAB9lCAB9kCABtlCAB1lCADuyxFADLy0FDkytEAAAMAXiDi60FAADuyhHDYqyGAABypGAADxypGADmq8EAAB6nEAqD2q8EAGADe6sDBy4DAB6jDAADe6sDADY6jDDuyyD6D0qmGBjzsuwDABjuyz0EANAB6jDABB") (by decide +kernel)
theorem r88 : batch 88 89 := oneBatch 88 (nTree "9-f_3_7u_9_PCBANXgiDiq8EAAqADyq0FADIysDDoqnEDFq2BBqyGAArDwynBAAB68EAJAlDiqeAADr68EDq64DAAD2q0FADhqyGAAAVeDi6pGAADtysDDwytBDuypGAADl6zEADhqtBAAB06CAVADey4DDtysDDEytBAADyq0FD1q2BD0qyGAAly4D3i4GAAEADR64GDQ6yGDaqtBDqi2BAADIy4DDHyjDAAAA2D3qhHAADiqtBAAA0D3i0FAAADA64GBy4DAAIAD2q2BADvimGDRytBDQynBBi2BABy4D") (nTree "9-f_3_7u_9_PCBAMXYAfiDi60FAAqDsq8EAADAitBAAqAD2q8EADuyhHDPypGADY6jDBy4DAAvD2qsDAACiBADM6hHDW6mGAAAWeDi6hHAADuyhHADLy0FDkitBAAD3itBALDpyhHAAAB1gCAALAATDxypGADdqmGAB6mGADxy4DADd6sDB6mGAAWAHDi6jDAB1vGABZABtwGAoA4D2qmGADSy4DAAAWDxy4DAADUq8EAAADa6hHABq8EANAnAD2qyGADuyhHADS6jDAB6mGAATDxypGAB6sDADi6sDDxy4DAAnAAEADe6kHBy0FABBAAB1wG") (by decide +kernel)
theorem r89 : batch 89 90 := oneBatch 89 (nTree "9-ff3_7u_9_PBAAVZAgiDi64GAAoADr68ED0qyGAApDr6zEAABytBAlDiy5BAADr68EDq64DAAAeDi6pGAADwytBDuypGAAvDx68EAaAB6yGABy2BADQ6nEDwytBAAAB0uCAUADc6yGDhy2BADl6zEDnynBAABs6CAZADyq0FD1q2BD0qyGAAB6jD") (nTree "9-ff3_7u_9_PBAAMAXYAiDi60FAAqDsq8EAADLy0FBitBAAqAD2q8EADSy0FDuyhHDPypGAAWuDxy0FAACiBADM6hHDWi2BAADD6nEBitBAAHATDi6nEAANPABy4DAABtvGABypGADi6jDDxy4DAAAGALABypGABZAB1yGAYAD2q8EAAGAQDf6hHAABy0FADM6hHBy0FAA6AHAWDi6jDAAAB9mGADSy4DAAADD6jDDCy4DAAPAWnDxy0FADMitBDgi2BAAAGDxy4DABloGABRADuyhHDCypGD3itBAAQAAeDi6hHAAByhHA") (by decide +kernel)
theorem r90 : batch 90 91 := oneBatch 90 (nTree "9-bf3_7u_9_PBAAVZAgiDi64GAAoADr68ED0qyGAApDr6zEAABytBAlDiy5BAADr68EDq64DAAAeDi6pGAADwytBDuypGAAvDx68EAAaAB6yGABy2BADQ6nEDwytBAAABjuyz40BAUADc6yGDhy2BADl6zEDnynBAABruyn40BAAZAD06rCD1q2BAABzjztgrB") (nTree "9-bf3_7u_9_PBAAMAYAqAD2q8EAGANAPDty4DAADD6jDAAoADfitBDWi2BAAABjk3xncADMitBBi2BAA6AQAD3itBADD6jDAA7ABjn5p8rBABryz88rBAAAQDf6jDAABjn5p8rBAAHANADi6jDAALADLy4DBypGAABj8k2ncAmA4ABjzsu8rBABz55k9rBABjzsu8rBAAGAPABy4DABZABjri-wOALAGAPADxy4DAAQABitBABj4uyncA1AeABjjzt8rBABjjzt8rBAABr2548rBAQABitBABRAQAD3itBABrh_hncABlwG") (by decide +kernel)
theorem r91 : batch 91 92 := oneBatch 91 (nTree "ZF3xQx3v__3OxDAMATAXnADtykHAABy0FAABy0FAADXy4DBirCAOABy4DABy4GAKADPinBApvAyABjy2xnuBABj2p4zYAABjyz0zYABjk_k1qBACCBABqhH") (nTree "ZF3xQx3v__3OxDANASAXpvDuyyGAABy8EAADuyxFAAFAGABzkn5luBABz4ryxYAABz0l2xYAAoABy8EAByxFAAAoADry8EAADuyxFAABzy-m2qBAnDpyxFDyi5BAAByzEAApGAoADry4GAAByxFAAByzEAAADry8ED0ibADjyxFAAAByxFAEAoDty8EDyqsDAAByzEAC3RAAByhH") (by decide +kernel)
theorem r92 : batch 92 93 := oneBatch 92 (nTree "ZF3xQx3v_v3OCBAXYABy0FABykHAHQABirCABipGAbAnAD2y4GAABqhHABqhHAEAnAvAABr09mkZAABry207YABsVABkU") (nTree "ZF3xQx3v_v3OCBANAXoAvDxy4GAAADlqjDAbDyqkHAAABjy7knZAAnADuyxFAAHBzkn5puBBz5x09aAAHSABj4uylvBABjyurihBABjmuy9hBAAnAAyDxyxFAAAHBrkn2lvBBrpm29hBAAApAByzEABZAbAoAvD2qkHAAAByxFABipGAHpvABqhHAABtTAABy8EEAvDuyzEAADuyxFBz5x05FABkUASAnAyDxyhHD3ipGAAAoABy8EABrm2nihBAABy8EAEADlqjDADxy8EB8UABR") (by decide +kernel)
theorem r93 : batch 93 94 := oneBatch 93 (nTree "ZFPMKu3r9PmKCBAXDiy0FAAqDyy8EAAHDWitEAAEAnAB75x05FAB75x0FABsT") (nTree "ZFPMKu3r9PmKCBANAXDi68EAAqDyq0FAAHDWqxFAAEAnABz5x09FABzui5PABsTASDf6xFAACxZAEABdABN") (by decide +kernel)
theorem r94 : batch 94 95 := oneBatch 94 (nTree "ZFPNr-3v_u3OiTAHMAQAAdDgirCAAAaAnAprBjnpr6rBBjsrusiBABj4ztsiBABjnpr-rBAArBjri2_RBjry03RAATANASAqArsBjz8m6rBBj4mttiBABjkvstiBABjz8m-rBAAsBjnht_RBjnps3RASAArBjjj--RBjjz82RAABjri2zOArBj4u4lcBj4u4hPAKAGAaAoApsBjjzn6rBBj8k-siBABj018siBABjjzn-rBAAsBj7g5_RBj7o43RApBj800lcBj800hPACCBAsBjkn5lcBjkn5hPEAFAGAgAjAnAoAqABr4ryluBABr80nwYABr4urwYAoABr4rypuBABr4ru8WAABrnpr2qBAAjAABrsru-iBAABr80ngYAnABzszxxYABz4m7kMCCZAoABr800xYABrkvrkMCBJCCRAqABr4u4xYABrkv4lM") (nTree "ZFPNr-3v_u3OiTAGANDc68EAAASDf6xFDuyhHAAHBzz8m6qBBz5x01aAAoABj4ryttBABjn00jfAASDf6xFAAAnABr0l2ttBABrzs4jfAEADW6yGAnAoAqABj4ry1tBABjr6knjBABjn00njBAoABj4ry5tBABjzk-yOAABzk3x_LAFAB6xFAB6zE") (by decide +kernel)
theorem r95 : batch 95 96 := oneBatch 95 (nTree "ZFPNr-3v_v3OicAHMARADTy0FADMirCDGinBAADsy8EAAEApBjsryxvBBj4ru0iBABj4u41cAKATA0D3qxFAANAsBj7g5_jBBj8084dABj7o4njBAAaAApBj8k2xvBBj0l-0iBAABj7g53fAp1Bj800tcBl0E1Bj800tPBj800RACCBADwqxFABjkn51cFARADTy0FAAAjAqDyy8EAAnABr80n0YABr4urgXADmy8EAABy8ECAJCCZABqxF") (nTree "ZFPNr-3v_v3OicAGANDT68EAAAqDyq0FAAADW6yGDlyzEAAAaDf6yGAAAoABy8EABr0l2xtBAyDxyzEAAADO6xFAqABj4ry1tBABjr6knjBAAADky8EAAEAB6yGAB6zE") (by decide +kernel)
theorem r96 : batch 96 97 := oneBatch 96 (nTree "ZFPNr-3r_v_OfCAqADwqxFAAD0qyGAEADi64GB68EALDaqtEAABjkn5ldAAoDtqyGAAAXDiy0FAHDOieDWitEBjk3x5zBABkVADc64GDDirCAB91E") (nTree "ZFPNr-3r_v_OfCANAXgDi68EAAAoDty4GAAnDpyxFAAHDOyyGDWqxFBrtktrbABrnpyxZAAoDtieAAnDpyxFAAADO6xFABjzk-uOAAqDyitEAAnDpqyGAAAHDWi8EABjjj7uOADc6yGBrtktrOAFASDi6xFADjyhHAAAaDi6yGADjyxFAAnAByxFACiBBj4ryhuBAEAB6yGABB") (by decide +kernel)
theorem r97 : batch 97 98 := oneBatch 97 (nTree "ZFPNr-3r9n_PiJAHQAAZADc64GADIirCDYinBAADx68EAAYDa6hHAABjz00ldAAcAD2ihHAAGABy0FABjyu4ldACCBAD3qxFBjhn5ldALADTy0FAADfyyDDcqeAnDp6xFAAoDt68EAAB0VACAJAB64G") (nTree "ZFPNr-3r9n_PiJAGAXDc68EAAASDf6xFAHDxyyGAAqABj4ru0tBABj47knjBoADxy4GAAqABj-g5taABj-g59ZAnDpyhHAABj8k-OAoABy4GABr0l-guBAAAaAgDf6yGAHD2qxFAAoABj4ru0tBABj010njBqAD2q0FAAoABj-g5taABj7g29ZAnDpqyDAABj8k-OAHjD3i8EAAnABr0l-0tBABrxt4njBAnAoAqABj4ru0tBABj47knjBABj010njBAoABj4ru4tBAB11EjqAD3itEAAnABrtp4taABrnpy9ZAoDtieAABrtktPAnAoAqABj-g5taABj-g59ZABj7g29ZAoABj-g59FABj8k-OAqABq0FABzknthuBASAaDc6zED0i8EAADBitEAAAaDc6yGD0ieAABrts43X") (by decide +kernel)
theorem r98 : batch 98 99 := oneBatch 98 (nTree "ZDPNn_3f_u3PiJAEAYADe6kHAByyDADt60FAAHABi2BABrn00hgBAGALADzyyGBqmGACDJAs7Bjxl2tYBtjC7Bj8k-wNBliCCBBCDRADzyyGABjyu4hgB") (nTree "ZDPNn_3f_u3PiJAGARAXDc68EAADB60FAAAAaADc6yGAC3ZAABjkvy1vBADjimGDkiyGAAAgADsq0FAAB6yGAADji2BAAAB19CAXAaAB6zEAAB60FAAaAB6yGADjimGBl-C") (by decide +kernel)
theorem r99 : batch 99 100 := oneBatch 99 (nTree "ZDPNn_3f-vXLCBASAXjDiyxFABqxFAAmAAnDpyyGAAByzEAAnDpyyGAAByzEADgqxFADnyzEDoqnEAAw3D2yzEAAAByyDAAADiyyDADkqmGBqnEAAOADiyyDADkqmGADzyyGBl_GAByyG") (nTree "ZDPNn_3f-vXLCBARAXDi60FADkiyGDoizEAAAnDzimGADcq0FDkiyGDoizEAADcq0FBiyGANHAaADc6zEACxZAB1BAByyGAEADc6yGDryzEABlBABJAEAaAB6yGAByzEABtB") (by decide +kernel)
theorem r100 : batch 100 101 := oneBatch 100 (nTree "JHNFv7X9tmzPBAAjDi6hHAAnDp6xFAAHDJiyDAAGARAoAzBrkvrqJBrkvruJABrth74FABrn0xhGAB04C") (nTree "JHNFv7X9tmzPBAASAjDi6xFAAnDpyhHAAHDJyyGAAGARAoAzBjmu4tGBjpu4xGABj4jnjGABkHABj4uy9FAaDc6yGAAC3ZAAGARAB1sCAB1qCABtrC") (by decide +kernel)
theorem r101 : batch 101 102 := oneBatch 101 (nTree "ZHLNv337YmfLcOAGALAPDQquCAA3D2yyGAADNqyGBi4GAA6AAABrt546YAAABrt5hrLAoD0qyGAAABjk3z4bAApD0i4GAAABrnhnpLAHAFAOADfyyDnAD2yyGBjsj--FABjx1niuBAD2yyGBjjj7-ZCABABjt54mYCARCBZADfyyDnAByyGAB7kntN") (nTree "ZHLNv337YmfLcOAHNADlyyGAAjAAARDe68EDty4GAAB7kn55YADN68EBq0FAAaDf6yGAAAnABqyDABjt8y6OAFABj744qMAB7s7hrLAAGARDe68EAA6AAAAB6yGAAAAB7knnpLAADf6yGnABqyDABjt8yO") (by decide +kernel)
theorem r102 : batch 102 103 := oneBatch 102 (nTree "ZHPNv_3_4uXLicAHNcAApDzihHADZipGAEAB6hHABj4m5pjBAADf6hHADZirCDx6xFByyGAAQDSiyDAACCBATABjkn59bABjsrjpMAAYADf6hHDgirCAAAkaAopBjz84ufBj0l-sdABjz84ufAoBjz84ifBjz84ifAopBjz842fBj0l-wdABjz842fGALAoDpqmGAADf6hHDgquCAAADf6hHDgquCAACAJAkoBr744yfBr018odoBr7442fBr018wdCARCBZADf6hHAnDp6xFAABzkn78X") (nTree "ZHPNv_3_4uXLicAGANRADT68EDsq0FDkiyGAADzimGAB6yGASDT6xFAAADW6yGBr744ifAAaDf6yGAAB60FARADkiyGAFAB60FABj-4k_YAB6xFAEADf6yGAADT60FDjimGAASDf6zEDuyyGAAB60F") (by decide +kernel)
theorem r103 : batch 103 104 := oneBatch 103 (nTree "ZHPNv_3_4mfLiTAHNQAArDuiyDAADdijDAAAcAD2ihHAAAGABqyGASABjym5pjBABjkvs5OACCBABqyGAAPADf6hHDgquCAAByyGEAYADf6hHAAGDZquCAAnDp6xFAAB7kntVACCZADkqyGAkB7kn55PBr018ghBCBJCCRARABrkn5lZABlC") (nTree "ZHPNv_3_4mfLiTAFARDe60FAAB6xFAGAB68EAB6zE") (by decide +kernel)
theorem r104 : batch 104 105 := oneBatch 104 (nTree "ZHLNv337bu_ODCALAPAkDiquCAADOieAoDt68EDpqmGAADqipGABjh38WA4D2qmGAAADhi4GArBjz0z2QBjz0zeAARASAArBjt0nuhBBjt0nmhBAABjn0z2MArBjt0nyhBBjt0nqhBAJAgDi64GAABieAD0qyGAABj0l2tb") (nTree "ZHLNv337bu_ODCANARAoDty4GAAgDi68ED2q0FAADOi8EADHqyGAAAgDi68EAADOyyGAAnDpqyGDtimGAABjyj7aApDuyyGADcq0FAoBr0l-stBBr0l-wtBAAgD2q0FAB6yGAABrxt4jfAaEADf6yGAC2ZAABrt0n-iBAC2BC3JAADBqyGAAAFAnABqyGARABjn0nqjBABjx9y6OAB7s7hrL") (by decide +kernel)
theorem r105 : batch 105 106 := oneBatch 105 (nTree "ZHLNv337bm_PcJAHKADOieADV64GDHyyDDZirCAAMAD2yyGAAdASADhi4GArBloEB9mEABqyGASArBtsEBj4u4hBABtlEACCBAD3qyGBtkCALAPDQquCAARAqABt6FAB9fAB10FACAJAB64G") (nTree "ZHLNv337bm_PcJAGARDe68EAAD2q0FBixFASDf6zEDuyyGAAD2qxFD3i0FA") (by decide +kernel)
theorem r106 : batch 106 107 := oneBatch 106 (nTree "ZHPNv_3__u3OiTAHKAYADe6kHABquCADt60FDPi2BAApBrn00hgBBrn00hgBAMAdA4D2qmGAAARASAArBjjj-6RBjjz8yRAAB1TArBjjz8-RBjjz8iBASArBzkn5xYBzpmt1NABjnpsjRACCBATAsBrkn5tYBrpmtxNABl_HEAYADe6kHABquCACCZDt60FAkBr8001uBBr8009uBCBJCCRABqmG") (nTree "ZHPNv_3__u3OiTAFARDe60FAAB6xFAGAB68EAB6zE") (by decide +kernel)
theorem r107 : batch 107 108 := oneBatch 107 (nTree "ZHPNv_3__u3PiTAHNQAArDuiyDAB60FAADe6kHDf6hHAAAcADzihHDZipGAAB1gHACCBATAs7B9uIB1jC7BtsIBtiCABt_HAAPADe6kHDf6hHDgquCDhinBAAjARAqArB1rDBlqDAB9eArB1pDBlpDAAB9oDEAYADe6kHDf6hHAACCZDt60FB6xFCBJCCRAByyG") (nTree "ZHPNv_3__u3PiTAFARDe60FAAB6xFAGAB68EAB6zE") (by decide +kernel)
theorem r108 : batch 108 109 := oneBatch 108 (nTree "ZHPNv_3__u_OiTAHKAYADe6kHABquCADt60FDPi2BAB64GAMAdA4D2qmGAAADhi4GArsB9nEBtmEABjkntlGAARASAArB9jGBtjGAAB9TArB9hGB1hGASAr6B12IBlsE6Bt0IBlrEAB15BACCBAD0qyGAAB1iGEAYADe6kHABquCACCZDV64GBqeCBJCCRAD2qmGAARABqyGABtnE") (nTree "ZHPNv_3__u_OiTAFARDe60FAAB6xFAGAB68EAB6zE") (by decide +kernel)
theorem r109 : batch 109 110 := oneBatch 109 (nTree "ZHPNv_3__m_PiTAHNQAArDuiyDAB60FADrieADe6kHDf6hHDt60FB6xFAAcAD2ihHAAGARABqyGArsBtoEB1mEABlnEASArB1sEBtrEAB1lEACCBAD3qyGAAsB1kCB9iCAAPADe6kHDf6hHDgquCDhinBDOieAAByyGEAYADe6kHDf6hHAACCZDV64GBqeCBJCCRARAqAB16FABlgBAB90F") (nTree "ZHPNv_3__m_PiTAFARDe60FAAB6xFAGAB68EAB6zE") (by decide +kernel)
theorem r110 : batch 110 111 := oneBatch 110 (nTree "ZHLNv33_enfLCBASXAjDiyxFAADkqyGDoqzEAAAkDiqtEAAAnDpyyGAAByzEAD0qzEAADQquCDRirCAAw3D2yzEAAABqtEAADQyyDBirCAAD0qzEADiqtEA") (nTree "ZHLNv33_enfLCBAqAwD2q8EAADPixFADfitEAByzEAADgixFADky4GDOitEAByzEANAHaAgAB6zEAByyGACxZAB1CAEAgAB6yGAByzEABtCAEADW6yGDlyzEAB9BABJ") (by decide +kernel)
theorem r111 : batch 111 112 := oneBatch 111 (nTree "NHOnvtf_1v_NDBARADby0FABijDAfD2y8EAAASDwytEAAoB75x8yZBrpmt3L") (nTree "NHOnvtf_1v_NDBALASDf6xFADPi0FAwD2qzEADjyhHDkytEAAnDti2BAABjhv4vJABytEAGADg6tEAC2ZAABrt001vBAnAtD2qyGAAEDLi2BAAB74-kpLAAAB9pBABytEAaArDzqxFADoqtEAEABytEABjymnzQAD0qtEABJAADkytEASABjm-4ukBABjx9h7O") (by decide +kernel)
theorem r112 : batch 112 113 := oneBatch 112 (nTree "NHPnv_f__mzPDAAYAeAjDi6hHABihHABihHAnDu6xFADk6tEDoiuCAADv6tEABiyDAtyDx6xFAADg6pGBipGAAdDdipGAAB6tEAAkDi6pGADuiyDBipGADuiyDDoiuCBipG") (nTree "NHPnv_f__mzPDAAaAjDi6yGADnqxFDoqtEAAAkDi6mGAADTyyGDnqxFDoqtEAASFALADT6xFAC3ZAAGABlvCABtuCABitEAGATDT6tEDwixFAB9uCAxB91CB9zCABRAGALATDT6tEAABluCABixFAxBt1CBtzC") (by decide +kernel)
theorem r113 : batch 113 114 := oneBatch 113 (nTree "dHPvv___4mfLWAAYAeAjDi6hHAADjymGADv6tEAGDZqmGAAB10HAZAkDi6pGAAAnDp6xFAAHDJiyDDIiuCAABcADjymGAzDx6tEADDikHAAA6B7kntpBB7kvslBADjymGDkqyGAAtyDx6xFAADg6pGBipGAACCZADk6tEAkDi6pGAB90HA6B7kn5pBB7kv4lBAABqyG") (nTree "dHPvv___4mfLWAAgjDi6yGAAnDpqyDAFDIykHADCy4GByyGADJy4GABymGADIq8EBquCAAkDi6mGAAAnDpyhHAAHDJyyGDIymGAABcAAfDi6mGAAADjykHDky4GA") (by decide +kernel)
theorem r114 : batch 114 115 := oneBatch 114 (nTree "dHLvv3_7bm_PDAAZAgADe64GDa6pGAADIiuCDOieAADt68EDp6tEDIiuCDOieA") (nTree "dHLvv3_7bm_PDAAaAgADf6yGDb6mGAAASDuyyGADIymGDkieBi8EADqymGADkquCBqtEANAGARDe68EDty4GAAB6tEAFAMSnAtxB14FBl0FABl2FAB9yFAtxB13FBlzFABt1FAtxBl4FB1zFAB11FABRALAFARAnAB1mFABZAB9lFABlmFABtmF") (by decide +kernel)
theorem r115 : batch 115 116 := oneBatch 115 (nTree "dHPvv____m_PDAAYAfiDi6kHAAnuDt60FAB6xFAB6xFoADr68EDv6tEAADJiyDDIiuCDPi2BDOieAAjDi6hHAAMDoiuCDqipGAB68EADj60FBiyDAeDi6hHAAnDt60FDu6xFAAB68EAuxDx60FAADc64GDg6pGAAAyDx6xFAABqmGAAtDx6xFAAAB64G") (nTree "dHPvv____m_PDAAaAgjDi6yGAAnDpqyDDti2BAADJqxFDPi0FAAAkDi6mGAADIq8EADryyGBq0FAAfDi6mGAADPixFADuyyGBitEANGARAXDi68EADmq0FAAqAFABtxFAB9wFABZADsq0FABlwFAFAMDT60FDsq8EAB1wFAB6xFABRALADi6tEDpypGADBq8EBixFABlxF") (by decide +kernel)
theorem r116 : batch 116 117 := oneBatch 116 (nTree "98ueN__42arPIAAHADci5BADl6rCAFAB6hHAGAB6xFAB7xtydAWeDi6hHADV6rCAADj64DAGDPq5BAAV7B7uqypEB7yr4hD7B7rquwEBzz8kPADj64DDa6rCD3qhHAB7nknvoB") (nTree "98ueN__42arPIAAFAVDi64DADuirCAGADkypGAABjsz0_iBAHABjjr41YAB8yCAD3irCAAADa6xFDjyhHAGDPypGAAHABr47hjGABr88mOAQAkDi6rCD3i4DAAABypGAGADkypGAABt8FABJ") (by decide +kernel)
theorem r117 : batch 117 118 := oneBatch 117 (nTree "98ueN__Y2arPRIAHAKDci5BASABy5BAtDx6xFAAABj88krbASA2D3ypGAAANAB9gCABjri78YAAAmBj4r41lBBj47hvgBACCBA7ANABjx1x5gBABj80x1MAAABju6h_YAIAeDiy5BADj6xFAGDPq5BAAB7rqu8TADj64DWGDPq5BAA7Bzk_pwZBzj7hrOAD3qhHBrn8k3gBACCRA7AAAmBr5x01lBBr09kvgBAAABzjrspL") (nTree "98ueN__Y2arPRIAFADi64DAAEAGAZDyixFAAAQDui4DAAABj80x7bADji5BHDZi4DAAB1nIAGABixFABi4DAkDi6rCD3i4DAAAEANABrx1x9gBABrz8mubABrhv49X") (by decide +kernel)
theorem r118 : batch 118 119 := oneBatch 118 (nTree "98ueN3_9-brPDBALAeDiyxFAADlipGDoitEAAAgDi6yGAAAGABqhHABypGA2D3ytEAADGibABipGAADM6hHBy5B") (nTree "98ueN3_9-brPDBArALDaqzEADJqxFAQDR6rCADjyxFByjDADxyjDD3irCAADcqxFABirCAQLAnAtDxyhHAAAB6pGAAZABytEABZAZADgixFABBAByxFAALAtDxyhHAAADC6tEAAZABixFAB788kP") (by decide +kernel)
theorem r119 : batch 119 120 := oneBatch 119 (nTree "98ueN3_d-brP3SAEAOAUDW6yGADayxFDjypGABytEABy5BAGAaAsD0itEAAN1Bt9FBt7F1Bl9FBl7FAoADp6uCAB1vIAABl8FAtABtoCABloCCDZAB6uCAHASADTizEDyypGD0i4GAACCBADoitE1BtxIB1sHCBJCCRADmytEA") (nTree "98ueN3_d-brP3SAEAQAVZDa6pGADxytEDji5BAGDPixFAAHDZ6rCAAB9sHAADI6rCDJqxFBi4DAADaqzEADjyxFAGDPixFAAHDJyyDDZi4DAABz4m59FAAZDyixFAADJqxFAAGAqDwixFAADT6tEAADni4DA") (by decide +kernel)
theorem r120 : batch 120 121 := oneBatch 120 (nTree "98ueN3__uf9PIHAHATAkDiinEAAsDsqrCAAADl6nEDk6uCAAAB6nEAAgDiizEAADE6uCDsitEBi8EAGAWDiqsDAADE6nEDsqrCBqjDCARAVAeAn7BtzIBtnC7B9xIB7knnxBABt-DAABtqH") (nTree "98ueN3__uf9PIHAGAZeAkDi6tEAAAsDsyuCAAADkytEDlqrCAAABytEAAHAQDR6rCAC3ZAAB16DADnyjDABysDADuirCABl6DAAQVAtDvytEADjyxFADD6rCDsysDBitEAADD6rCAAADmq8EABqzEAFADjyhHADsysDD3itEAB8FAAB95DA2D3itEADjyhHDsq8EAB6pGAAAVABysDAAABt6D") (by decide +kernel)
theorem r121 : batch 121 122 := oneBatch 121 (nTree "98ueN3_f-f9PVBAMAVDiy4DAAsDsitEDwi8EAABi4GAArAD3yrCAADL6kHDW6yGAnBlnCB1mCAA4D3i4GAAADL6kHDQ6yGDJizEDPinEAAyD3yrCAANDTizEAADA64GBibAAAgDi64GAABi8E") (nTree "98ueN3_f-f9PVBAqA2D3itEAALDsqzEADjq4GADR6pGBqrCADA6pGAAMAAVwDxysDAAAAHDZ6rCAABl7DAAGADJy4DArABi4DAB7kn55FAHADnyyDABtfAB7kn5FACxBAAAGAsB9-DB99DAB98DAAeAkDi6tEAAADqq4GADAytEByuCAAMAAHAQDR6rCADJyyDBi4DABZAVBt8DBl8DAAB17D") (by decide +kernel)
theorem r122 : batch 122 123 := oneBatch 122 (nTree "98ueN3_b-f9PVBAMAVDiy4DAAsDsitEAABi4GAArAD3yrCAADL6kHDW6yGAnB7ym59oBBlgCAA4D3i4GAAADL6kHDQ6yGDPinEAAyD3yrCAAKDRibAABqrCAAAgDi64GAAABznx0lY") (nTree "98ueN3_b-f9PVBAqA2D3itEAAEADR6pGDjyxFDqqrCAABy4DAGANADSy4DAABzkntpwBACiBADI6rCBi4DAAHAQADnyyDADR6rCBz4ry9eAAB18DAAB96DAAeAkDi6tEAAADqq4GADAytEByuCAAMAAHAQDR6rCADJyyDBi4DABZAVB75xzwNB97DAABt7D") (by decide +kernel)
theorem r123 : batch 123 124 := oneBatch 123 (nTree "98ueN3_f-b_P3SAEAPAYADb6kHDaqtBAAaDb6mGAADx6nEAB9zEAOADayxFDW6yGDjypGBytEACDZAD26uCAB9hEAGAbADdqsDDvqhHAACDJABinECBBCDRAByxF") (nTree "98ueN3_f-b_P3SAEAQAVZDa6pGADxytEDji5BAGDJq0FDPixFAAHDZ6rCAABltHAABi4DAAnDpyxFADVq4DAAHDZi4DAAeD2qrCAGDP6tEAAB9qEAGDPixFAAB7kn5FAANDsy4DADVq4DAADVixFAAGAqDwixFAADT6tEAADni4DA") (by decide +kernel)
theorem r124 : batch 124 125 := oneBatch 124 (nTree "98ueN___uf9NsBAEAPAWfDi6kHAAnDt60FADW6yDBqjDADJq4DDZqyDDoqjDAAAgDi6yGD2ixFAADwi0FDoqjDAAsD1qjDAABi8EADWi0FBqyDAaAgDi6yGABi8EABi8EAVAeAmnBlzIB1xInB1yIB9wIABl-DAABlqHAGANAhDiqsDAAqDtq4DAABqjDABizEADwi8ED1qjDACDRADiizEBi8E") (nTree "98ueN___uf9NsBAMAVDi64DADjq4GDmq8EAADmq8EACiJDT6xFBqzEAAeDi6xFD2qzEAAByjD") (by decide +kernel)
theorem r125 : batch 125 126 := oneBatch 125 (nTree "98ueN__7uf9NDCAkArADwi0FAAEAgDi6yGD2ixFAAfDi6kHAAQBjtxx3lBBjx10tgBABixFAAqAAWDxq4DAAB6kHAAUDi6yGAAZBjtk5jfBjtk5jfAAEADi6kHQZBjj74oYBjj74oYZBj47ktNBj47ktNABj88yoXANAqABq4DABixFAAYADb6kHDQ6yGAB60FAB60F") (nTree "98ueN__7uf9NDCALAZeAkDi6tEAAADjyhHADMytEBqrCAAsADmq0FACiJAB6xFADAyxFAAAMADR64DAC3ZAAB7kn59aADMyyDAnABz4m5pwBABjnk7ifAAQVADpytEADI6rCDni4DAADB6xFAAFADi6xFDjyhHAANABjzsy9tBABjzsyhuBAAB14DAMAVDi64DAADVq0FAnABrpm2pwBABjrqrifAZkADyixFABBADAyxFAADMytEnBjzsy5tBBjzsyhuB") (by decide +kernel)
theorem r126 : batch 126 127 := oneBatch 126 (nTree "98ueN___uf9PsBAEAPAWfDi6kHAAnDt60FADl6nEBqrCADJq4DDv6nEDZqyDAAAgDi6yGD2ixFAADwi0FAB6nEAUADW6yGDl6nEDoqrCAAdD1qyDADk6uCBitEABqjDAaAgDi6yGAD06uCADj6yDDnixFAAD3i8EAAB6uCAVAeAmn7B1zIB1nC7BlyIB9mCAnB9yIBlxIAB1-DAAB1qHAGANAhDiqsDAAqDtq4DAABqrCABizEADbinEDQquCACDRADiizED3i8EA") (nTree "98ueN___uf9PsBAMAVDi64DADjq4GDmq8EAADmq8EACiJDT6xFBqzEAAeDi6xFD2qzEAAByjD") (by decide +kernel)
theorem r127 : batch 127 128 := oneBatch 127 (nTree "98ueN__7uf9PDCAMAXAkDiinEAAAEAnDt60FDz6yDAB6nEADv6nED06uCBi0FADvqrCD0itEAAsADxqrCD2itEAAAuDx6nEAADK6yGAAAWDxq4DAAD0itED1qyDAAk0D3i0FAAAADQ6yGDj6yDAQZBjjj7wYBjjj7wYZBj4jn1NBj4jn1NAAzDxqrCAADcixFAANDsixFAAADj60FBjjj70Y") (nTree "98ueN__7uf9PDCALAZeAkDi6tEAAADjyhHAD0qrCBitEAsDsqnEAAADjyxFBytEAAMADR64DAC3ZAAkBjzsypuBB15DADMyyDBirCAAMAQVDi6rCADjyxFDvytEABitEADB6xFAAFADi64DDjyhHABitEAABl5DAB6xFA2D3itEAAAMDd64DAADMytEDVqrCnBr09m2OB0FAAAMAB64DABB") (by decide +kernel)
theorem r128 : batch 128 129 := oneBatch 128 (nTree "RHuJ_9n-261PBAAiDi6kHAAnDq60FAAGDJq4DAAHASajApAz5Bjkn7yJBj4z82J5Bj0942JBj88y6JABj094qJABjz8yuGAz5Bj094-HBj88yiI5Bj094qIBj88yuIAaz5Bj4z8-HBj4z8qI5BjszziIBjszzuIz5Bj88y6GBjszz-G5Bj88y-GBjk3xxHAB84C") (nTree "RHuJ_9n-261PBAARAiDi60FAAnDqykHAAGDJy4GAAHASajApAz5BjkvyxJBjkvy9H5Bj01x9HBjkvy5GABj4u4pJAB0HAz5Bjkvy1JBjkvypI5Bj01xhIBjkvy9GAaz5Bj01x1JBjkvyhI5Bj01xpIBj01x9Gz5Bjkvy5JBjkvytI5Bj01xtIBjkvyxHABjhvytGAZDc64GAAC3ZAAHSAaAjB15CB14CAB93CAB13CAjBl5CBl4C") (by decide +kernel)
theorem r129 : batch 129 130 := oneBatch 129 (nTree "RHuJ_8n-261PBAAiDi6kHAAnDq60FAAGDJq4DAAHASapAz5Bjkn72JBj4m-6J5Bjkn76JBjkn7qKABj094uJAz5Bj094iIBj094mI5Bj094uIBj094mJAaz5Bj4z8iIBj4z8uI5Bj4z8mIBj4z8mJz5Bj88ymHBjszzuH5Bj88yuHBjk3x5HABsG") (nTree "RHuJ_8n-261PBAARAiDi60FAAnDqykHAAGDJy4GAAHASapAz5Bj4j51JBj4u4hI5Bj800hIBjkvylHABj4u4tJAz5Bj4u45JBj4u4tI5Bj01xlIBjkvytHAaz5Bj8005JBjkvylI5Bj800tIBj01xtHz5BjkvypKBjkvylJ5Bj01xlJBjkvy5HABsGAZDc64GAAC3ZAAHSAjBt5CBt4CABt3CAjB94CBj8k7S") (by decide +kernel)
theorem r130 : batch 130 131 := oneBatch 130 (nTree "ZHrN-m3_e3vPCBASXADfyxFDVqtEAADDibARAwD2yzEAAvDx68EAAAB1oCAByzEArDzyzEAADQqbDRieAZD0qnEAADQqbDRieAAwADzyzEAAANADe64GBqtEABzsrj1MAADVqtEAAvDx68EAAABkL") (nTree "ZHrN-m3_e3vPCBAqAwADyq8EAAEADuibAAHNDTy4GDcqxFAABjk3nqSAB68EANAB68EArBj42zmhBBj42zqhBAAZDe68EADOitEBixFAAvDxy4GAAASDfitEDDi4GBjx1xxoBABjkvy1KANAHaDf6zEADryyGBi4GAAvABj884mNABZAEAvAByzEAAZBrtk2xgBBrtk21gBABjszx7MAEADlyzEAB9xFABJ") (by decide +kernel)
theorem r131 : batch 131 132 := oneBatch 131 (nTree "ZHvN-v37-_mOxTAGLATZDgqtEADFqtBBqnEADSqtBAADVqnEDWitEAAJAB60FACDJATDgqxFAABrxl2lYHAMADWitEADSinBAACABAkpBju6muhBBju6mmhBpBju6myhBBju6mqhBCARCBZADe6kHDj60FA") (nTree "ZHvN-v37-_mOxTAFARDe60FADO6xFDjimGAADCy4GDWqxFzBj4j51pBBz4m5phBADf6xFAAGADky4GAB68EADlyyGDWqxFA") (by decide +kernel)
theorem r132 : batch 132 133 := oneBatch 132 (nTree "ZHvN-v3_-_vONBAEAiDi6kHAnDq60FAAB68EAnADx60FAAGDPqtEABibAHDPinBAABttHAvDx68EAAAGDPqtEABibADWinEBinBAGAs4D3qzEADsqnEAAAXDiqtEAABqxFAAXDiqtEAADyqxFBi0FCDRAXDiinEAABitE") (nTree "ZHvN-v3_-_vONBAXADe60FADO6xFDjimGAGvDxyzEAAAaBjy7kzIBjy7k3IAvDxyzEAAaBj4u4hHBj4u4pHADyq8EADnqzEAEDKibAABjkn5lG") (by decide +kernel)
theorem r133 : batch 133 134 := oneBatch 133 (nTree "ZHvN-v3_-7vOfCATZAkqDwqxFAAAHDWinEADSinBDRibAABqnEAAYDb6kHAADx60FDoqzEADOibAAAYADi6kHADq60FBq5BADx60FAHDOibDni0FAAB8aASAKDRibAABqzEAAZD0qnEAAB17F") (nTree "ZHvN-v3_-7vOfCAEAnADxyxFAAFDYimGAAZDe68EDyq0FAAHDO6zEDnqxFAAB8aAAvDxyzEAACiBADe60FDO6xFAaBju6h3IBjy7k7IANAqAwD2q0FAAB68EAB6xFAFAB6xFABB") (by decide +kernel)
theorem r134 : batch 134 135 := oneBatch 134 (nTree "ZHvN_-3_4y2JiJAGPAYADe6kHDf6hHAAB60FAbDdqkHAACDJATABlgGABlhBAQAYADe6kHDf6hHAAB6xFACBBAByyG") (nTree "ZHvN_-3_4y2JiJAGRAXAoDry4GAADBykHAAAFDIykHAADW6yGAAAAZAgDe64GADW6yGDjq4DAAAHijB1lDBlgDAB9iDijB9jDBjpur6FABlhDADf6yGBqyDASADf6xFAAHDryyGAByhHZDc64GAByhHABjkvsHAC2ZADV64GDW6yGAASAXApDryyGAADBykHAAADe64GBq4DAAAgDe64GADW6yGDjq4DAAAijB9kDBt_CABjpm76FADe60FAAnDqykHAAABjkntH") (by decide +kernel)
theorem r135 : batch 135 136 := oneBatch 135 (nTree "ZHvN__3_4-3LiJAGPAYADe6kHDf6hHAAB60FAbADyy4GDzyyGDZqmGAACDJAdATAB92HABt0HABljBAQAYADe6kHDf6hHDgirCAAB6xFACBBABy4G") (nTree "ZHvN__3_4-3LiJAGRAXAoDry4GAADBykHAAAgDe64GD2q4DAAADBykHAAAAnDyipGDzimGAAAZAHijB9lDBtgDABljDijBlkDB9-CABthDABt-CASADf6xFAAHZDc64GAByhHAByhHAZDc64GAByhHAByhHAC2ZADV64GDW6yGAASAXApDryyGAADBykHAADcqxFAAAApD0i4GADjipGijBllDB1_CABtiDADcqyDDyipGBimGADe60FAAnDqykHDzimGAAAB6yG") (by decide +kernel)
theorem r136 : batch 136 137 := oneBatch 136 (nTree "ZHvN__3__-3OfJAGPAYAiDi6kHAqDtq4DADPq5BDqy4GBqkHAoDyqkHAAHSTadBjkn76VBjtpjzVABj0946UAaBj-oyzVBjn8pyUAadBj4z86UBjrytyUABj88yiUABr09p-qBADZquCDPqtBAADt60FDPq5BAAmApBj8k2xjBBj8k2lRABjri2rQAbADyy4GDZqmGAAXArBj4m5xjBBj4m5lRABjnknrQAdATAsBrkn5pcBrhn5pPABj0l2pYABjkn5pYAMAOAiDi6kHArDqi2BASaz5Bjkn76VBj4z8iW5Bj094iWBj88ymWz5Bj0946UBj88yiV5Bj094iFBj88ymFaz5Bj4z86UBj4z8iF5BjszziVBjszzmFz5Bj88yiUBjszz-D5Bj88y-DBj88yiEADt60FDyy4GBipGABirCABy4GACABAB60F") (nTree "ZHvN__3__-3OfJAHSXApDryyGAAFDHyhHAABi5BAAgDi6yGD2qyDAABi5BAADjimGACiBAGZAiBjz8mmnBBj88yiTABjn8pulBAiBj4j5xnBBjnpruTAARADeinEADji5BDWi0FADCy4GAz5Bj4j5ppBBj4u4hoB5Bj800hoBBjz0n-CAZDc64GADji5BBjrytulBAB6yGAEAgDi6yGADVibADtieAByhHADji5BACiBAiBjhvy5mBBj88y2SAAXDi6xFDxyhHAADyipGBimG") (by decide +kernel)
theorem r137 : batch 137 138 := oneBatch 137 (nTree "ZHvN_-3__-3OiTAGNPAqDtq4DAAYDb6kHAAHATApsBjjzn6rBBj8k-siBABj018siBApBrtxx1cBj800hPABrx10xvBAADe6kHADZquCDPqtBDq60FAAbADyy4GAAAHATArsBjz8m6rBBj4mttiBABjkvstiBArBr5py1cBj4u4hPABrhv4xvBACDJATAsBrkn5tcBjkn5hPABt9EAAPDQquCAARASAqrBjjj--RBjjz82RABjjj--RAABjri2zOArBjjj--RBjjz82REAYADe6kHAADDirCAACDZB60FCBBCDRABy4G") (nTree "ZHvN_-3__-3OiTAFARDe60FADO6xFADWi0FAGnDqykHAADJy4GAz5Bjhvu8yBBjy7kzqB5Bjx10zqBBj80zqUAnDqykHAAz5Bj4j59IBju6hrH5Bjt0xrHBjz0nuDADf6xFAAHZDc64GABzz8m2rBANnAsBr0l2tuBBr0l2xuBABrzs4zfAnABr0l25uBABrzs43fAAZDc64GABzpm55fABrtk29fAGAZDe68EDyq0FAAB6yGAaDf6zEDzqxFAAB64G") (by decide +kernel)
theorem r138 : batch 138 139 := oneBatch 138 (nTree "ZHvN__3__-3PiJAGPAYADe6kHDf6hHAADt60FDu6xFDPq5BAAbADyy4GDzyyGDZqmGAACDJAdATAs7BtvIBlkC7B9sIB1iCAB1_HAB9jFAQAYADe6kHDf6hHDgirCDhinBAAB60FACBBABy4G") (nTree "ZHvN__3__-3PiJAGRXAZgDe68EADky4GDmq0FAAAADe60FDtykHAAAvDty4GAADf6yGDzqyDAAADB60FAAAAZgDe64GADW6yGDjq4DAAC3ZAAHijBtmDB9gDAB1jDijB1kDBl_CABliDAaADf6yGABqyDADjipGB1-CASADf6xFAADji2BADDyyGDVixFAz5B85CBsY5B8vCBj80n6GAAAZDc64GADji5BB99CAB6yGASXAagDf6zEADlyyGDnqxFAAAADe60FDf6xFDtykHDuyhHAADuyyGADe64GDyq4DAAAAgDe64GADW6yGDjq4DDli4GAADji5BijBtlDB9_CAB1iDADe60FAADji5BADWi0FAz5Bk6CB0Y5BkwCBj80z6G") (by decide +kernel)
theorem r139 : batch 139 140 := oneBatch 139 (nTree "ZHvN_-3__-3PcTAGNPAqDtq4DAB6xFAAHDuiyDADi6hHB60FADiquCAZoDyqkHAABloHAB60FAbADyy4GDzyyGAACDJATAs7BlvIB9jC7B1sIBjkn5RAB19EADiqtBARnADt60FDu6xFDyy4GDzyyGAASZaoApAz5Bjkn72JBj4m-6J5Bjkn76JBjkn7qKABj094uJABjkn72JAoAz5Bj094iIBj094mI5Bj094uIBj094mJABj094iIApAz5Bjkn72JBj4m-6J5Bjkn76JBjkn7qKABj094uJAZaoAz5Bj4z8iIBj4z8uI5Bj4z8mIBj4z8mJABj4z8iIoAz5Bj88ymHBjszzuH5Bj88yuHBjk3x5HABj88ymHAz5Bj4z8iIBj4z8uI5Bj4z8mIBj4z8mJAnDq60FAAZapAz5Bjkn72JBj4m-6J5Bjkn76JBjkn7qKABj094uJAz5Bj094iIBj094mI5Bj094uIBj094mJApAz5Bjkn72JBj4m-6J5Bjkn76JBjkn7qKABj094uJHAQArDuiyDAB60FAADiirCAapDzihHAABt9GADt60FB6xFACBBABy4GCARCBZAiDi6kHAAnDq60FDp6xFAAB8G") (nTree "ZHvN_-3__-3PcTAGNRoDty4GADVq0FADzqyDADi60FDOyhHAsBk-BBk9BAAiDi64GD3izEAADqq4DBq0FAjDi6xFADyitEADuyhHADWqyDAsBsgCBs_BAADV64GAHDlyyGDnqxFAAnDpyhHAAz5BjhvyhKBjhvy1I5Bjx1x1IBj80nmHAARiDi60FADVizEADtieDOi8EADzqyDAB09BADO6xFDW6yGDmixFDkiyGAAZDi64GADyitEDWi8EADuyhHAB8_BAjDi6xFD3itEAADni0FDli4GAHASpDuyyGADWqxFADyq4DADi60FBykHAAjDi6yGD3i8EAAB64GAiDi60FADzinEADtykHDAq4DAAADW6yGAnDqykHAAz5BjkvyhKBjkvy1I5Bj01x1IBj80zmHAAiDi60FAAnDqykHDpyhHAAB8G") (by decide +kernel)
theorem r140 : batch 140 141 := oneBatch 140 (nTree "ZHvN__3_-_3OfCATZkqADyqxFAADZqmGADsqnEDni0FAAADiqtEAAHsDsqnEAABy4GABqnEAAYDb6kHAADx60FAAHAopsBjjz07rBBjzk-siBABj0l-kGABjjz07rBAoBrz00xvBBr0184iBAAYADi6kHADJqkHADpqmGBitEADx60FAAHDni0FAABr0101uBAPALADiquCADsq4DADj60FDkqmGDlipGAADx60FAAZAopBjzk2xjBBj8k2pRABjzk2xjBApBjzk2xjBBj8k2pRAAbADyy4GBqmGABj0l2xY") (nTree "ZHvN__3_-_3OfCAEAagDi6yGADlyzEADpyxFAADji5BACiBDOitEADe60FBjyz0nmBAAvDxyzEADO6xFADe60FDyq4DBimGAARDT60FADjyxFBitEAB6xFAFAXDi6xFDxyhHAADyq0FBimGAdAD0i4GABBAB68E") (by decide +kernel)
theorem r141 : batch 141 142 := oneBatch 141 (nTree "ZHvN_-3_-_3OfBAOAiDi6kHAAnADt60FDyy4GAAGZDoqnEABq4DADJq4DDDi0FAADWitESz5Bjym2_sBBjym27J5Bjym2nKBjym2rKz5Bjyz0zqBBjyz0vI5Bjyz0jJBjyz0nJAADCquCDDirCAA2D2y4GAAGABqtECDRAAAAsDsqnEATDgqtEAABrpu4ldADWi0FA") (nTree "ZHvN_-3_-_3OfBASXDi6xFAAADlyzEADpyxFAADyitEADninEABi4GAARADeinEAGaDc6yGAnABykHABjyz0rmBADxyzEADjq4DDJq0FAAaDc6yGAnABykHABj4j59oBADxyzEADjq4DAAZDc64GAAByxF") (by decide +kernel)
theorem r142 : batch 142 143 := oneBatch 142 (nTree "ZHvN__3_-7_ONBAOAiDi6kHAnDq60FAAAGDJq4DDoqbDPqxFDZqyGAHADOieDWitEz5Bjh3t4xBBjxtuoyB5Bjh3toyBBjk3xxyBABzkn7wcAnADx60FD2y4GAAGdkDiquCAADJq4DBqbADTinEBqtBHAkDiirCAABieABk5CA2D2y4GAADoqzEADWinEBqxFAACDRAXDiinEAADni0FBjkntlkB") (nTree "ZHvN__3_-7_ONBAXiDi60FADjimGDninEAAASjDi6xFAAnDqykHAAAGDJy4GBr0l2pvBABr8k25gBADji5BAaDc6yGADCy4GByzEAvDxyzEAAGBjkvyxyBBj4j5lIAr3D2qzEADjimGDeinEAAAAZDc64GAGHsBr0l-suBBr0l-wuBABrtk2xeABr8k2leAHBzknt1uBBzpm51eAnAD2qyGBimGAADc64GAGBrxt4zfBr8k2pd") (by decide +kernel)
theorem r143 : batch 143 144 := oneBatch 143 (nTree "ZHvN__37-7_OVTAGNAbAD2qkHAAEADe6kHDt60FAAiATDgqxFAABqyGAHDWinEAABrkvshdA6APADx60FAAHATDgqxFABibABibADgqxFBqyGACDJATDgqxFAABqyGADPqxFDZqyGAAAtD2qmGAADgqxFAB6kHAAYAiDi6kHAnDq60FAAAADOieDWitEz5Bjh3t8xBBjxtusyB5Bjh3tsyBBjk3x1yBnADx60FD2y4GAAHADOieDWitEABirCABz0l-0bACDZgDiibAADli4GBj0l-wkB") (nTree "ZHvN__37-7_OVTAGNARADxy4GADcq0FADAi5BAAjDi6xFAByhHAADc64GAHBr0l-8uBBrtk29eAARAiDi60FADjykHBinEAASjDi6xFAABykHADW6yGDji5BABjkvy1yBAByhHAAgiDi64GADji5BDlibAAAajDi6yGAAAnDqykHAABr8k2hhBADO6xFDji5BAz5Bj4j5lIBj4u4tH5Bj800tHBjz0nmDAAnAyDxyxFD3i5BAAAAB60FAADe60FADO6xFz5Bjsj2hIBj4u4lH5Bj8009GBjz0n6C") (by decide +kernel)
theorem r144 : batch 144 145 := oneBatch 144 (nTree "ZHvN_-3_-7_OOAAYAiDi6kHAAnADt60FDyy4GAAHD0i4GADwieANBjpm5r1BBj5ps7KAqDtq4DAAAB97FAnADx60FD2y4GAAGdABquCABq4DHABirCAAxDx60FAAdDhibAABqzEAAgDiibAADli4GBj0l-okB") (nTree "ZHvN_-3_-7_OOAAZAgiDi64GADlibADpyxFBq4DAAajDi6yGAAAnDqykHAAABy4GADT6xFADryzEADjyxFDCq0FDnqzEAAApyDxyzEADeibAAB6xFAAARDT60FAGHsB95BB8EAB7hn5RABr8k2leAHBr0l-0uBBrtk21eAnADxyxFAAADB6xFAAADT60FGBt1BBl1BAaAAjDi6yGAAnDpyxFAAByzEACxZAADT60FAHBzknt1uBBzpm51eAAyDxyxFAAAB60FABR") (by decide +kernel)
theorem r145 : batch 145 146 := oneBatch 145 (nTree "ZHvN_-37-7_OPNAGZAD3qxFAEAYDb6kHAABibALABinEABJAADx60FAALDdquCAAHDOibDni0FAAB96FAXaDiinEAD0itEDni0FAADOi4GADiirCAnDq60FAAz5Bjh3tgzBBjmm5zzB5Bjh3twzBBjk3x5zBAQADe6kHBirCADni0FBjknt1kB") (nTree "ZHvN_-37-7_OPNAFAXiDi60FADninEABykHADO6xFAaDc6yGAGDxy4GADjqyGAnDpqyGAAz5Bjsj2tIBj4j5tH5Bj800xHBjn0tmDAnADxykHD2q4DAAGNABy4GABjkvy5zBAz5Bj4j5lJBj4u45H5Bj8005HBjz0n2DAnA3D2qyGAAADAyxFAAAAZDc64GAGHBr0l-4uBBrtk25eABr8k2peAHBzknt9uBBzpm59eAAgDe64GDCq0FADW6yGz5Bj4j5tIBj4u4xH5Bjsj2tHBjr6pmDAirABinEAAGBrxt43fB90BAGHz5Bjkvy9yBBju6hzqB5Bjt0xzqBBjz0nqUz5Bj5h5pmBBjy7k_oB5Bjx10_oBBj80z-TAz5Bj4j5pIBj4j59G5Bjsj29GBjnpu6CANAoDxy4GADc68EAABqyDAEADuyxFADV64GAABB") (by decide +kernel)
theorem r146 : batch 146 147 := oneBatch 146 (nTree "VHv7_vv_-z0NBAAfiDi6kHAAnuDt60FAABiyDADDiyDByzEAArDzynEAADCq4DAAnuDx60FAADHyyDAHDPinBAABz01z2IADHyzEAHDPinBAABzy-krzBLAwDxq4DADnyzEAAAByyDAHAlDiinBAABi2BA1Bz4-4gIBzk_ykHAhADey4DDHyyDAHADni0FADx60FBjh_4ilBAnDx60FABz01ziJA1Bz4-4sIBzk_ysHAAnDt60FAADDiyDA") (nTree "VHv7_vv_-z0NBAAoAzDxytEADjq4DAAGDJq0FDPixFAAfDe60FAHDP6nEAABjyzziGAHASiBjkvy9qBBjkvypJiB74mttPBjkvytJAiBjhvy1lBBjyzziGAAnDqq4DAAGDJq0FAAB60FAAGADTy4GDsq0FAAMADb60FSB9wBBlwBABz4m51bAApAAuDxynEAAAB60FACxZAADI60FABz4m5pvB") (by decide +kernel)
theorem r147 : batch 147 148 := oneBatch 147 (nTree "VHv7_vv9_z0NVAAYAfiDi6kHAAMADmy8EDzyzEAB60FAAnAAxBjmm7qZBjmm7qZAABjk_y4YAlDiy2BAAAnDq60FAABjmm7mYADDi2BDIy8EDHyzEAADHyyDAHA0Dxi2BAAnSiBjh_4uGBjh_4uGiBjk_4yGBjk_4yGSiBjh_4uGBjh_4uGiBjk_4yGBjk_4yGAnxDx60FAAABjp-4-FAAiBjm-mywBBjm-mywBAnxDx60FAiBz808iIBz01zmIABzz00pzBAi1Bzk_y0IBzk_ymH1Bzk_y4IBzk_yuHAuAAxDx60FAAGABq0FAaAB9-FABj42zgGAADJq0FAAACCZAkAxB7kn59gBB7kn5hhBABr-wx3O") (nTree "VHv7_vv9_z0NVAAxDxy8EAADji5BAAGDPixFADe68EAfBjym-iwBBjym-iwBAHDPi0FAAfDe60FAB7kn51NAiBjkvyxlBBruy8OAzDxytEAAAGDJ68EAADb60FBsE") (by decide +kernel)
theorem r148 : batch 148 149 := oneBatch 148 (nTree "VHv7_vv9-z0NxTAGAPAAbDeqsDAByyDADq60FDsq4DAAkABryz8iiBABr-wx7OAAFArADzyzEAARABzhv45iBABtyFAARAATABj0ln9bABtrBAABj47yoMCDJABixFAHAKADwi2BAAaABjm-mqwBABj42z0gBACBBASABjyz8ufABjyz8ifCARCBZADj60FAfDe6kHABzk_ykIAiBzk_ygJBzk_ykJ") (nTree "VHv7_vv9-z0NxTAFAMARADjykHAADvytEADb60FAGDJ68EAASB1wBB9vBAAoDpypGAADDymGAjBjzk7qYBj0lnvNAARDe68EDty4GAADg6tEBypGAGAoDry4GAAAADP6nEyBjxl2ljBBjzsy_ZADlymGADVi5BA") (by decide +kernel)
theorem r149 : batch 149 150 := oneBatch 149 (nTree "VHv7_vv9_71PVIAGADmq0FDoqnEAAAYADby2BAinxDx60FAHASkp5Bjk_4yJBj4zz2J5Bjk_4-HBj4-yiIp5Bjk_42JBj4-y6J5Bjk_4qIBj4-yuIkp5Bj4zz-HBj4zzqI5Bj4-y6GBj4zz-Gp5Bj4zziIBj4zzuI5Bj4-y-GBjk_hxHABz01z-HpzDx6nEAAABjy-yuGABiuCAzDx6nEAHASk5Bjk_4yJBj4zz2J5Bjk_42JBj4-y6Jk5Bj4zz-HBj4zzqI5Bj4zziIBj4zzuIABzk_y6GADDi2BAAnDx60FAHASp5Bjk_4yJBj4zz2J5Bjk_4-HBj4-yiIp5Bj4zz-HBj4zzqI5Bj4-y6GBj4zz-GABz01ziIAzDx6nEAHAS5Bjk_4yJBj4zz2J5Bj4zz-HBj4zzqIABzk_y-GADDi2BAADx60FAaDbitEAABjk_4qJ") (nTree "VHv7_vv9_71PVIAEAxDxy8EAAaDbquCDfieAADji5BDeibADCiyGAS5BtxHB95E5BlxHB15EAzDxytEAACiJAaDbquCAAGDJ68EDH6tEAABsFADB60FAAdDdqmGAC3JAADmixFDzinEDoizEAAXDi6tEDxypGAABixF") (by decide +kernel)
theorem r150 : batch 150 151 := oneBatch 150 (nTree "VHv7_vv9771PICAPAAnxDx60FAADmq0FADeqsDAByyDAABq0FAAHDxiyDADayzEAADx6nEADayzEAADmq0FAADzyzEAAXAdBjkvsxvBBj4u41iBABj4m7yhB") (nTree "VHv7_vv9771PICARXAZADe68EDZqmGAB6tEAAFAB60FADP6nEBi2BAZAiD3izEAAABy8EAC3RAADDi0FAnDti2BAABt8CATAZADg6tEDxypGDZqmGAADDymGA3D3i2BAABzmm5xhBAoAEABy8EABJABi2B") (by decide +kernel)
theorem r151 : batch 151 152 := oneBatch 151 (nTree "VHv7_vv9-71PCAAYAfiDi6kHADzyzEADt60FDDiyDDv6nEDoqnEAAwDxq4DDoqnEADhinBDzyzEAAAByyDAhDiyyDAAAHDuiyDAB60FAB60FAuDx60FAADgquCDoqnEABixFAADg6mGABr4z8ukB") (nTree "VHv7_vv9-71PCAAoAzDxytEAADe68EDZqmGAB6tEAaDbquCADT6tEDZqmGAADdqmGADji5BBixFARAFAlADI60FABimGABinEAHATXAB6nEABRAyBjx109jBBzkn5phBABt7CAHMATDTymGAABjsj-uYABZAjB17CB7pmtlQ") (by decide +kernel)
theorem r152 : batch 152 153 := oneBatch 152 (nTree "VHv7_vv_-_7NIAAZAiDi64GAAqDtq4DAADDiyDDUyzEAAAoADx68EAADHyyDDOy5BAanp5Bzn0x5oBBzn0x9oB5Bjy-pyTBjy-puBA5Bzh_m0TBl6EAn5Bzn0x5oBBjuqu-S5Bzh_m0TBjuqu-SAAwDxq4DAAADOyxFByyDAxDx68EAAbDeqsDAADoi8EABjyrrmVAAhDiy4DAADDiyDA") (nTree "VHv7_vv_-_7NIAAoAzDxytEAADWquCADaqrCBqpGAaAAnuABq4DAAGDJ68EAASB1QBtQAADsq8EADCy4GAAARADTy4GABRABq4GAApAAuDxynED2qrCAABi5BAARABq4DABZ") (by decide +kernel)
theorem r153 : batch 153 154 := oneBatch 153 (nTree "VHv7_vv_-__NgAAYAfiDi6kHAAnuDt60FAABiyDADDiyDByzEoAB68EADHyzEAADOy5BADHyyDDJijDBinBAhADey4DDHyyDDOy5BADx68EBi0FADt68EADDiyDAAuxDx60FAAAZAB64GAHADPi0FDoi8EAAB74m5xYAACDZDi64GAAATDwi0FADJiyDAB64GADcizEBi8E") (nTree "VHv7_vv_-__NgAAoADxytEAAFAaDbquCAADlqrCADyq4DADCizEASBjsj2tsBBjsj2xsBADaqrCDIqpGDCiyGDeibDOi4GAABqmGAAuDxynED2qrCAACiBBi5B") (by decide +kernel)
theorem r154 : batch 154 155 := oneBatch 154 (nTree "VHv7_vv9-__NPAAYAfiDi6kHADyytEADq60FDr68EAAAHlDiinBAAnDq60FAB68EAB68EADxq4DADfyxFDhy5BDzyzEAALAhDiyyDAADj60FB68EADe64GDOy5BDx68EAnp5Bzz005IBj5xzqmB5Bj4-k5oBBj4-k9oBA5Bzk_ygEBj5xzqmBAuAAxDx60FAADcibADoi8EABjtx8yrBAAB64GAAZAB64GAB68E") (nTree "VHv7_vv9-__NPAAoAzDxytEAAaDbquCAAHGDH6tEDyixFDZiyGAADlqpGADyq4GASBjsj2tsBBjsj2xsBADe68EDH6tEDyixFBiyGABqpGAaAAGARADTy4GAABq8EADIq4GAAFAMADb60FDjykHASBlxBBtwBABlrBABr8sy1YAARADTy4GABRADIq4GAAAXADg6tEADN68EABZAFDUq8EAABqtE") (by decide +kernel)
theorem r155 : batch 155 156 := oneBatch 155 (nTree "VHv7_vv_7_bPIAAZAkDi6pGAAsDvqrCAABiyDAoADx6tEAAFADHyyDDOy5BAnp5Bzz0xzTBj4rjrmB5Bjk_h5oBBjk_h9oBA5Bzk_ywBBj4rjrmBADJizEBibAAwDxqrCAAADByyDDDijDAAzDx6tEAAADfyyDABquCAAhDiquCAABiyD") (nTree "VHv7_vv_7_bPIAAnuAxDxy0FAAZDcq4DDgi5BAADBq4GAADWquCABqrCAoADty8EACiRAAGDH6tEAASBtZB74mtRACiBDgi5BDeibAAAoADxy8EADbq8EAAATABqrCABZ") (by decide +kernel)
theorem r156 : batch 156 157 := oneBatch 156 (nTree "VHv7_vv_7_fPVBALASXADfyxFADEy5BAArDzyzEADmytEDDi8EAAB6tEAPABqrCABytEAw3D2yzEAADNynEAAAADxiyDADdyyDDg6pGAAAOAByyDABynEAAkDi6pGAB6tEADx6tEAADOy5BDby2BABynE") (nTree "VHv7_vv_7_fPVBAMRXAfDe60FAAGADP6tEAC2ZADkqmGDlqrCAAHADW6nEADqymGASBrsj59fBrsj59fABquCAAnDyq4DADlqrCAAGDH6tEAASB74mtlPB74mtRAD0qrCAADxy8EDCixFASBjkvytsBBjkvyxsBAAD0qnEADmq8EAEDLi2BAABjhv4tiBAAw2D2q0FAADPypGAAAAsAB6tEABJAADg6tEAADkieABipGAlAAARDe68EADP6tEADWquCBqmGADg6tEAD2q0FADjy0FDky8EAAAADty8EADWquCDlqrCA") (by decide +kernel)
theorem r157 : batch 157 158 := oneBatch 157 (nTree "VHv7_vv_73fPDAAZAkDi6pGAoADv6tEAABiyDAArDuiyDABqrCABqrCASlDiibAADrieABiyDADHyyDDJijDDby2BBynEAzDx6tEAAADfyyDDNy2BABquCAAhDiquCAABiyD") (nTree "VHv7_vv_73fPDAAnuxDxy0FAAZDcq4DDgi5BAAADIq4GDOipGAAAZAApADbquCBqrCAAGDH6tEAASBldBtcAAaABquCABRAAZAiD3ibAABquCADty8EBquCAAoADxy8EAADbquCDfieDVibAAATABqrCABZ") (by decide +kernel)
theorem r158 : batch 158 159 := oneBatch 158 (nTree "VHv7_vv97_fPNAAZAkDi6pGAAoDp6tEAAB6nEAoADx6tEAAFADHyyDDOy5BDby2BAnp5Bjk_4yyBBzz009oB5Bjk_h5IBjk_hlJA5Bjk_4yyBB94EADJizEBibAAuDx6nEAAAFDYyyDAAB74mt1OAzDx6tEAAADfyyDBy2BAAB6mG") (nTree "VHv7_vv97_fPNAAoAxDxy8EAAafD0quCADD6nEDji5BAB60FAD0ieADjq4GADCixFASBjkvytsBBjkvyxsBAdD0qpGAADB60FAAaf4D2quCAAAADD6nEADH6tEAAAGADP6tEDZqmGAAHADlymGSBl_BB74mtRABr800laAGATADTypGABRABqmGAADIymGAAAXADe68EADP6tEABZAHDWqtEADBq8EDui5BBixFAiD3izEAAB99B") (by decide +kernel)
theorem r159 : batch 159 160 := oneBatch 159 (nTree "VHv7_vv973fPDAAZAkDi6pGAoADv6tEAABiyDAADuiyDABqrCASlDiibAADrieABiyDADHyyDDJijDDby2BDxiuCAn5B1yHBt6E5BtwHB14EAzDx6tEAAADfyyDDNy2BABquCAAhDiquCAABiyD") (nTree "VHv7_vv973fPDAAoAxDxy8EAAaADbquCDZqpGDfieDVibAAFDXq4GAABi5BAaADbquCADZqpGADH6tEBymGACiRAAGDH6tEAASB9cBlcAARXADe68EADP6tEABZADWqtEAAkDui5BADi6tEDIymGBixFADuibADIymGA") (by decide +kernel)
theorem r160 : batch 160 161 := oneBatch 160 (nTree "VHt7_7v9o2_LCBAPAAfADe6kHDdyyDADj60FBq4DADDiyDABqrCAAh2D2qkHAAARDtq4GAABqpGAA3D2yyGAAABq4GARDtq4GAABqpG") (nTree "VHt7_7v9o2_LCBAMARADjykHAAHTDvymGAABi4GAfD2q8EADe60FDg6mGAAZAiABjx1xpJABrt0xxGABjx1xtJAHDlymGADdq4GBipGAnDyipGAAAfADg6mGhB9lHB1lHABjkvs7FAlAEAaDg6mGAAoABquCABjx9pigBAZAiBjjruuYBj4ryzNABrh30rMAd2Bjkn5hjBBjjjn7Z2Bjkn5ljBBjjjn_ZACiJC2ZAAB6mG") (by decide +kernel)
theorem r161 : batch 161 162 := oneBatch 161 (nTree "VHv7__v__y0NCAAYAfiDi6kHABqkHADdqkHABy2BAhDiyyDAAAnDt60FAADDiyDABrsry7LAuxDx60FAAaABjzk7uZABjz84mZAAHAwABiyDAABjnk72YAAmB7kn55gBBrsz86QAAwDxiyDAAABjzk72Y") (nTree "VHv7__v__y0NCAAZAiDi64GADPypGDmq0FABy4GAAkDi6pGAADTy4GDmq0FAAaAfDi6mGAAAnDti2BAAAHDPymGABjry8utBABjhvy1qBACiRCxZAAMDN60FABzjz8yfARBzjz8ufBzjz82f") (by decide +kernel)
theorem r162 : batch 162 163 := oneBatch 162 (nTree "VHv7_-v__61PCAAYAfiDi6kHABqkHADdqkHADW6mGBy2BAhDiyyDAAAnDt60FAADDiyDB6nEAuxDx60FAABquCAApzDx6nEAAAB6mGADsiyDAAAkDi6mGADtq4DBiyDADtq4DBiyD") (nTree "VHv7_-v__61PCAAZAiDi64GADmq0FDWquCDZqmGDoqnEAAAnDqq4DADTy4GDmq0FDWquCDoqnEAADsq0FADZqmGDlqrCAARFAMXAfDi60FAADninEABykHAC3ZAAHjBl7CBt6CjB96CBl6CA3D3inEAAAB1eAHATADT6nEDwi0FAB16CABRAB18CAHMTAfDi6nEAADni0FABymGAB95CA3D3i0FAABleAfAjy3ABl9CABteABl8CABj4z0nGAyB98CB97C") (by decide +kernel)
theorem r163 : batch 163 164 := oneBatch 163 (nTree "VHt7_7v9t2_PDAAYAfADe6kHABy2BADJiyDDPi2BAADt60FDJiyDDPi2BA") (nTree "VHt7_7v9t2_PDAAaAfADg6mGAAFAoDtieAD2quCDOipGAAASDui4GDwi8EAABj09pikBABymGAATDvymGADji2BBi0FABi4GAMAFARDe60FDtykHAAA2D2q8ED3ipGAAAB1gBAGATZAoAxBj0l25jBBjsry3dABj010hjBABRAxBj0109jBBr8sypZABr8sylYAlAGAZAioABj8srqcABZABj8srqPABj8sruYAiB1rFBtpFAABjsruuY") (by decide +kernel)
theorem r164 : batch 164 165 := oneBatch 164 (nTree "VHt7_6v9t-_PbIAHNApDriyGADMiyDAADSiyDAAKADW6mGDYinBAACBBA3D3ymGABthCABjxtjrvBALAOADe6kHDdyyDB6mGARDtq4GAAhD2qkHAB1nEAB00CACARAB6kH") (nTree "VHt7_6v9t-_PbIAFARDe60FADjykHDmitEAAAHDW6nEADvymGD3i4GAA2D2q8ED3itEAAAA4D2quCD3ieAAAB7hn59QATDg6nEAABqtE") (by decide +kernel)
theorem r165 : batch 165 166 := oneBatch 165 (nTree "VHt7_6v9t2_PWIAHNAQDSiyDAAARDtq4GAABikHAcAzD3ikHAAIDQy2BAABjtsjjhBADjymGAfDiy2BAA5BtgIB1-EACABAB60FAAnDt60FAAfDi6kHAAAADHqrCAfADe6kHABy2BALADvqrCADNq4GBq4DABkK") (nTree "VHt7_6v9t2_PWIAHTDvymGABi0FAAfD2qtEABi8EAADjykHAABr808wwBAARnDtykHADfitEAAAAZABq4GABjt00psBfADe60FAD2q8EBitEAqAGAZAz5Bj5h51JBjpu4hI5Bjt00hIBjhvylHAzBjpu45JBjx1xlIABr8009FAABjpu4tJAfA2D2q8ED3itEAABquCA2hADjq4GAz5Bjt005JBjhvylI5Bjt00tIBjx1xtHAAnzBj5h5lKBjt00hJzBjhvypKBjx1xlJAAzBjpu4psBBjx1x9oB") (by decide +kernel)
theorem r166 : batch 166 167 := oneBatch 166 (nTree "VHv7_-v__-bPiTAHNASpvDuiyGAAB6tEAADg6pGBqrCAArDuiyDAADk6tEBqrCAPADdyyDBiyDADdyyGAqs4BtjIBjkv49uBABljIA4Bz4us9PBjkv49uBAQDRirCAACBBASDuypGAA5Bz010xaBtgFGAPADdquCDvqrCADV6pGDBy5BAACBJADdyyGA2D3ypGAAABrnpsnjBCARCBZAB6tE") (nTree "VHv7_-v__-bPiTAFAMRfDe60FAADlqrCAB6nEAADe64GAAGDH6tEAASB74mtxPBlZAAZDa6tEAADD6nEDvypGDjq4GBq8EAAjq2D3itEAADP6tEAAZADe68EADP6tEAABy4GADNinEADVixFADvypGBquCAGAZAB68EADPypGDWquCAAaDb6nEAAB64G") (by decide +kernel)
theorem r167 : batch 167 168 := oneBatch 167 (nTree "VHv7_-v__-fPVBAIAkDi6pGAoADv6tEAGAHDOiyGDniyDDzihHAADjypGAR5Bzh3zmnBBzh3zunB5BrpusrJBrpusvJADOieAanDzymGABjjjtlzBA5Bjhnn7xBBjhnn_yBADjymGA5Bj420hqBBj420xqBAApDv6nEAABiyDASAoDp6tEAAB6nEAByyDAh3D2yyGAAADhymGABiyGAAXDxiyGAABypGAAHASDuiyGAABymGA2D3ypGAAABrnpsnjB") (nTree "VHv7_-v__-fPVBAMRXAfiDi60FADmq8EADqykHDvypGD0qmGDzinEAAAnAAGADPypGABquCAa4D2quCAAAB6nEADqymGASBl-BB74mtVABqrCAADe64GADlqrCAGDH6tEAASB74mtxPB9-BAAnuADyq4GABqmGADkiyGAB64GAADe64GABZAAwAADi6tEABq8EAAmAAB64GC2BC3JAAjq0AAA2D2q0FD3itEAADP6tEAAAADe64GADWquCBqrCAiDi68EADry4GD0qnEDzinEAADP6tEBqnEAAiDi64GAADlqrCABquC") (by decide +kernel)
theorem r168 : batch 168 169 := oneBatch 168 (nTree "VHv7_-v__2fPDAAZAkDi6pGANArDuiyDADoqrCDYikHAB6tEADvqrCDrieAADv6tEDOieADjymGA5BswCB0XAAwDxqrCAADfijDAAzDx6tEAAADfyyDABquCAAhDiquCAADniyDDOieA") (nTree "VHv7_-v__2fPDAAZAiDi64GAAnDqq4DABibADIq8EDOitEDCixFAAAnAApADbquCDqqrCAAAGDH6tEAASB1cB74mtVAAApABqrCABZARXADty4GADPypGABRABquCASADvypGDfitEADI6nEBquCABq4G") (by decide +kernel)
theorem r169 : batch 169 170 := oneBatch 169 (nTree "VHt7_7v_u_vNgCARAXAoADxq4GAAAFADe6kHDayxFDyqkHAADcizEDPi0FAB1hHAAuDx60FAAAYDe6kHDByxFAABizEAbAeDzyzEAADSinBAADA6kHBinBACAJAB60FAASAeAjDiyxFAAByzEAAHDliyGADdqkHAADdqkHAADA6kHA") (nTree "VHt7_7v_u_vNgCAdhAoDpqmGAADaqnEAAARADkiyGACiBDPixFDeizEADW6mGBtpCADDymGAAAwD2qnEAADb6nEBixF") (by decide +kernel)
theorem r170 : batch 170 171 := oneBatch 170 (nTree "VHt7_7v_v3PPICAFAeAjDiyxFAADnyzEDoqnEAAATzDxqpGAARDhy2BADjyyGDDihHBqmGADDinBAByyGAARDnynEADdyyGDhymGAAHDni2BADdyyGAAhD2qmGAAnBzuyz2NB74m5NADjymGDnynEAATZAkDiqtEAADwi2BADpqpGAABixFAAzDxqpGAAABqmGAaADcixFABqmGAAB94F") (nTree "VHt7_7v_v3PPICAFARfADe60FAADW6mGACxZATBzu6kzlBB9XAADvynEADjy0FADVixFAHBjs7m6DBjj7y2CAjA2D3itEAAAAHDW6nEDlymGAAAB7knn1LADjipGDVixFADvynEHBjs7m-DBjj7yiDATaADg6nEABq0FAADty0FABRAZABq0FAB6mG") (by decide +kernel)
theorem r171 : batch 171 172 := oneBatch 171 (nTree "VHt7_7v_r3PPhZAFAIARfDiy2BAADjymGADwynEAABihHAAeAjDiyxFAADnyzEDDikHAADxqpGDDikHADdyyGAARADzymGAAAByxFAByxFAGAoAD0qmGAAEABqpGCDJAAAHATDwi2BAAAAB1xFAkB74jn1OBrkn78eCABCDZAuDxi2BAAADgi0FBj8ss_e") (nTree "VHt7_7v_r3PPhZAHMAhApADqqpGADoqtEAB6mGAAnDui5BAABq8EAARfADe60FACxZAABlYADjykHADPymGAApAAAAuDxymGAADg6mGAB7kn5lgBAAAGAZAqDyq0FAAAB6mGEAaDg6mGABy0FABy0FABrkn5xgBADE6mGDji2BDKieAAEAaDg6mGADjy0FBieADty0FAB1XABBAAZAkq2D3ixFAAAAEAB6mGAAB7knn1LAAfADe60FAAB6mGABykHAADkieDuibAADN60FBlpCAAfDi6mGAADjy0FARBj5h5poBB9pC") (by decide +kernel)
theorem r172 : batch 172 173 := oneBatch 172 (nTree "VHt7_7v_u3vPICAFAeAjDiyxFAADnyzEDoqnEAAAhD2qkHAAHnDt60FABqpGADNq4GDPi2BAADj60FDNq4GDvqpGAAoADxq4GAADcixFBqmGAAuDx60FAAADPqtEA") (nTree "VHt7_7v_u3vPICAFARAfADe60FABitEADjykHADvynEADVixFADDi4GB1pCAnAyD3ipGAACiJAB6mGAAaABynEABZATaADg6nEABq0FAAzAAZABq0FABRABq0FAZABq0FAB6mG") (by decide +kernel)
theorem r173 : batch 173 174 := oneBatch 173 (nTree "VHt7_6v_u3vPdIAFALAeAjDiyxFAADnyzEDoqnEAABqkHAlAAn3D3ymGAAKDSinBAArBzkn5lgBBlhCAADe6kHBinBAAfDiinBAADvikHBynEACARAiD3ynEAADj60FABtmCAANAaADcixFD3i0FAAAB60FACABAaAuABjs7pqwBAB1_BABlyF") (nTree "VHt7_6v_u3vPdIAFAnuDyq4GADNykHAAAqDyq8EAB60FADDqtEAZABrn0x5lBABrk30nSAAfAqDyq8EAABynEADvynEADCixFBibAApADi6nEDqqpGDoqtEAAAGABq0FABz4m55Y") (by decide +kernel)
theorem r174 : batch 174 175 := oneBatch 174 (nTree "VHv7__v_-z0NeVAGAbDdqkHArDzyzEAAEAB6kHABr4m5pvBAAKAB6kHAD3ymGAABzhn5pSAPAuDx60FAAHAaDzixFAATBjh3zgvBBrjz0ngBAB1-FABq4DACDJADsixFAATABi0FAB9tBAAYAfDi6kHAAnDq60FDzymGArDzynEAAABzz08glBABy4DACDZAuaAkAmBjsj2xxBBjmm2jwBAB9qBAB7pm51MAAmBjjj21xBBjmm2rwB") (nTree "VHv7__v_-z0NeVAEADi64GABytEADsq0FAB68E") (by decide +kernel)
theorem r175 : batch 175 176 := oneBatch 175 (nTree "VHv7__v9_z0NxVAGAbDdqkHADmy8EDzyzEAAEADe6kHBy2BABzkv4pBADsq0FAACAJAkAmxBtiGBthGxBliGBlhGAB1rBAAnuDt60FAABy4GAAYDe6kHABy2BABZAAfiDi6kHADIy8EAlDiy2BAADDi2BDIy8EAAHADwi2BABikHAiBzk_ygKBzk_ykK") (nTree "VHv7__v9_z0NxVAEADty8EDvytEAARDe68EDty4GAAB6tE") (by decide +kernel)
theorem r176 : batch 176 177 := oneBatch 176 (nTree "VHv7__v9-z0NVBAGADdqkHADzyzEAAEADe6kHDPinBDxiyDABz8007KARAB95FABz4usVAAfiDi6kHADj60FAAHDPi2BAABtvEnuDx60FABy4GADDinBBymGHAlDiinBAABi2BA1Bz8084JBz808sIADjy4GA1HDPi2BAAiBz01zkKBzk_yoKAAHADhikHABl_FAiBz01z4IBz01zkJ") (nTree "VHv7__v9-z0NVBAMARAXnDxykHAADA6pGAAAiDi64GABytEkDi6pGAAGDJy4GAAB0EAAkD3ixFAAAB64GAATAkDi6tEABypGAAB64GAEAB64GABJAGARDty4GAABypGAADe64GDg6pGDvytEA") (by decide +kernel)
theorem r177 : batch 177 178 := oneBatch 177 (nTree "VHv7_-v9_71OVBAGADdqkHADmy8EDoqnEAAAfiDi6kHADIy8EAAlDiy2BAAB60FADjy4GAzDx6nEAHABikHABlsHAASi5BkyCBj-ou6K5B8wCBj-ou6Ki5Bj8s4xKBj8s41K5Bj8s4xKBj8s41K") (nTree "VHv7_-v9_71OVBAEAiDi64GADty8EDvytEDWquCDlibAADxy8EAADWieAGDH6tEAASn5BsrCBju6h7G5BspCBju6h_Gn5Bj4j51IBju6hnH5Bj4j5hJBju6hvHAdDdqmGAB6tEARAB68EABJ") (by decide +kernel)
theorem r178 : batch 178 179 := oneBatch 178 (nTree "VHv7_-v9-71OVBAGADdqkHADoqnEAAEADe6kHDW6mGBinBASABymGABl4BAAfiDi6kHADj60FADv6nEADWitES5BthIB1_E5B1gIB9-EakDi6mGAAB60FABinBADjy4GA1Dv6nEAASi5B8xCBj-ou6K5Bz4j7kIBj-ou6Ki5Bj8s4xKBj8s41K5Bj8s4xKBj8s41KAHABikHAB9rH") (nTree "VHv7_-v9-71OVBAEAiDi64GADvytEDWquCDlibAAzDxytEAAAaDbquCAGDH6tEAASnp5B9zHB17E5BtvHBl4EA5Bj4j5pIBj4j59Gnp5BtzHBl7E5B9uHB13EA5Bjsj2tIBj4j5tHAGDH6tEAASn5BkrCBj-oj_G5Bj4j5tIBj4u4xHn5Bj4j55IBj-ojvH5Bj4j5lJBj4u45HAAaDbquCAXDjykHGDH6tEDJy4GAAS5Bjsj29GBjnpu6C5Bj800xHBjn0tmDADCqmGAAGADT6tEDdqmGAAMADjykHS5Bjsj2tHBjr6pmD5Bj8005HBjz0n2DAB98HAdDdqmGAB6tEARAB68EABJ") (by decide +kernel)
theorem r179 : batch 179 180 := oneBatch 179 (nTree "VHv7_-v9_71PVDAGAbDdqkHADmy8EDzyzEDoqnEAABq0FAAafDi6mGADIitEAAADjy4GAzDx6nED3ikHAASi5B0yCBjsjt9K5BkxCBjsjt9Ki5B0xCBj8s45K5B0wCBj8s45KAcADiy2BADv6nEDIy8EAADx60FABt6G") (nTree "VHv7_-v9_71PVDAEAiDi64GADty8EDvytEDWquCAADxy8EAADWieADCiyGASn5B8rCBsX5B0pCB8Wn5Bj4u4hKBj4u41I5BjkvylKBjkvy5IAdDdqmGAB6tEARAB68EABJ") (by decide +kernel)
theorem r180 : batch 180 181 := oneBatch 180 (nTree "VHv7_-v9-71PVBAGADdqkHADzyzEDoqnEAAEADe6kHB6mGAB9_GAAfiDi6kHADj60FADv6nEADWitES5B1hIB9_E5B9gIBl_EakDi6mGAADj60FB6nEABinBADjy4GA1Dv6nEAASi5BsyCBjsjt9K5Bzk_y4JBjsjt9Ki5BsxCBj8s45K5Bz5prwFBj8s45KAHABikHABtsH") (nTree "VHv7_-v9-71PVBAEAiDi64GADvytEDWquCABibAzDxytEAAADCixFAaDb6nEASnp5Bl0HB97E5B1vHBt4EA5Bj4j51JBj4u4hInp5B1zHBt7E5BlvHB93EA5Bj8005JBjkvylIASn5B0rCBkX5Bj4u45JBj4u4tIn5Bj4j5lKBj4u4hJ5BjkvypKBjkvylJADCixFAaDbquCADjykHS5Bj800hIBjkvylH5Bj800tIBj01xtHAMADjykHS5Bj01xlIBjkvytH5Bj01xlJBjkvy5HABl9HAdDdqmGAB6tEARAB68EABJ") (by decide +kernel)
theorem r181 : batch 181 182 := oneBatch 181 (nTree "VHt7_7v_u__NgCAPAAYAfADe6kHDdyyDADOyxFDxq4DAAnDt60FAAhD2qkHAADDiyDABr0tjhNAHDriyGDsiyDDPikHAARDwynEAADayzEAAuDx60FAAADcizEDPi0FABjts4_fAARAXDxq4GAAbDyqkHAByyGABJAByxF") (nTree "VHt7_7v_u__NgCAdhoAD2qmGAAEADW6mGDlynEDji5BAAHDW6nEDlymGAAqDwixFAAB7knn5LAAuDxynED2qrCAACiBDW6mGDPixFADeizEABjtxxrsBAARADkiyGABykHAAHDlymGADVi5BABjt84iSZABqnEABynEAAwD2qnEAAAMDT6nEAABixFADyixFADBykHDlymGBizE") (by decide +kernel)
theorem r182 : batch 182 183 := oneBatch 182 (nTree "VHt7_7v_v3fPWCAHcAhvD2ihHAASDTyxFAAByyDAAjDiyyDAADniyDBqrCAAeAByxFAADniyDADvqrCDNymGABz5h5zaAAgAwD2ixFAATDgqtEDvqpGAAQDSiyDAABr0105aAATDgqtEAAuDxi2BAAAB74mtNPABquCABqmGABquCAAhkDiquCAADsyzEADjyyGDkqmGDNynEAAAwDxqrCD2qnEAAAjDiyxFAABqpGAAzDxqrCADayzEDNymGAAAeD2yzEAADNynEAnBz5h57aBz5h5ja") (nTree "VHt7_7v_v3fPWCAZAqw2D2q0FAAEDKieAAFDU60FDjykHAATDg6nEDvymGAABjxl2xbAAEADbquCDqqrCAAMAB6nEABJAAEAuD2qrCAACiBDg6mGAFDUitEAABj010lGADZqpGAB6nEAAEAuD2qrCADg6mGDvynEDeibAABquCASAB60FAdBjhn5lkBBjhn5xkBAAfDi6mGD2quCAADjy0FDvynEAHRBjx1xzIBjx1x3IRBjt00hHBjt00pH") (by decide +kernel)
theorem r183 : batch 183 184 := oneBatch 183 (nTree "VHt7_7v_r3fPkbAFALASADayxFADKyyDAAByyDADhy2BAArDzynEADxi2BAaA6B7ym5hvBBj4j5nwBABj4-yghBAGAdAD2qmGAAEADgquCADTqpGBqrCCDJATDvqpGAABj4rj1OADxqpGBixFCABCDZADgi0FuDxi2BAABjxt4_uB") (nTree "VHt7_7v_r3fPkbAEAaDg6mGAD2quCBieAAnADty0FAAGAMABzym5lvBABzpujjhBAABzyj21bADIq8EAAFARDe60FDtykHAAHDW6nEDlymGAAABlaATDg6nEDvymGAAD2q0FB8N") (by decide +kernel)
theorem r184 : batch 184 185 := oneBatch 184 (nTree "VHt7_6v_v3fPbVAFALASDTyxFAAByyDADhy2BABynEAGATADTqtEADLquCD2qnEAABixFCABCDZABi0F") (nTree "VHt7_6v_v3fPbVAFAMARDe60FAAHDW6nEACxZAGAB9bABlbADqqrCABquCAAHDW6nEAADsq8EBitEA2D3itEAAAAABtaAAnDty0FADlynEAAAAB9ZADvynED2qrCADCixFBieAEADkieDuibAAAB6nEATDg6nEDvymGAABq0F") (by decide +kernel)
theorem r185 : batch 185 186 := oneBatch 185 (nTree "VHt7_7v_u3_PqCARAXAoDrq4GAADSq4DAADLq4DAATAAoDpqpGAABqrCABqsD") (nTree "VHt7_7v_u3_PqCAFAMARADjykHAADvynEADfitEDVixFADDi4GBjt00lpBAHDlymGADdq4GBipGAnDyipGAABynEAAaDg6mGABynEAzAAZA2D2q4DD3i5BAAABzhvrqvBAABr5xxzbABq4DAZAwD2q0FAATDgixFAABynEABi4GAApD0qpGAABq4DAApDvynEAB6mGABR") (by decide +kernel)
theorem r186 : batch 186 187 := oneBatch 186 (nTree "VHt7_6v_u3_PWCAHcAhvD2ihHAASDTyxFAAByyDAAiDiqsDADniyDBqrCAjDiyyDAAB60FAAzD3ikHADayxFAAAAfDiinBAADj60FDNq4GDmq4DDniyDAAAgAwD2ixFADkq4GAAABqtEABquCAAhDiquCAADsyzEADj60FDNynEAAAzDxqrCADayzEDNymGAAAeD2yzEAADj60FDNq4GDmq4DA") (nTree "VHt7_6v_u3_PWCAZAqAw2D2q0FAATDgixFAAAB60FAAEADbquCDqqrCDuibAAMAB60FAsBjhv4xkBBjhv41kBAAEAuD2qrCAACiBATDgixFAAAB60FADZqpGAAB60FAAEAuD2qrCABynEACiJBquCAMAB6nEABJAAfD2quCAADvynEDDi4GAADjykHBjt001pB") (by decide +kernel)
theorem r187 : batch 187 188 := oneBatch 187 (nTree "dHv__v_79_7NBAAejDi6hHAovDt68EAB6xFAADj6xFBq5BADu6zEABq4DAntDx6xFAADIy4DAZDc64GAGDPqtBAopq25Bjuqu2EBjuqu6EABjuqu2EABjuqu2Eq25Bjy-pyDBjy-p2DABjy-pyDABjy-pyDA5Bjuqu2EBjuqu6EAp25Bj5xzyFBj5xz2FABj5xzyF25Bjp-yyEBjp-y6EABjp-yyEADPqtBDNqeAAB68EAvDx6zEAADIy4DAGDPqtBADcqeA5Bjuqu2EBjuqu6EADc64G5Bj5xzyFBj5xz2FAADV64GABy4DAgDi64GAAAoDt68EAB6xFABq4D") (nTree "dHv__v_79_7NBAAnuAxDxy0FAADHqyGDWi2BADe60FDyq4DBqrCAzDxytEAAADI60FDHqyGAAAotADvytEAADH6xFDD6zEAB68EADT6xFBieADDi8EALDTyhHABjy-pmrBADe68EBzmu49kBoAzDxytEAADWquCADaqrCDIqpGBi4GAAHDTyyGABqxFARDTy4GABlvBADa6xFBrym5nrBAApABynEABZ") (by decide +kernel)
theorem r188 : batch 188 189 := oneBatch 188 (nTree "dHv__v_9_7_OBAAfiDi6kHAnuDt60FADl6nEDCq5BDDi2BBy8EAABq5BADv6nEADCq4DDDi2BBy8EAlDiy2BAAnDq60FAADCq5BDDieAAnxDx60FAADOy5BADCqtBAikp5Bjh_k7sBBjh_kjK5Bjh_kjqBBjh_k3Ip5Bjh_k_sBBjh_knK5Bjh_knqBBjh_k7IAp5Bjh_k7sBBjh_kjK5Bjh_kjqBBjh_k3IADl6nEDOytEADCqtBBiuCAzDx6nEAADOy5BADCqtBAik5Bjh_k7sBBjh_kjK5Bjh_k_sBBjh_knKA5Bjh_k7sBBjh_kjKADCq5BDDi2BDOytEA") (nTree "dHv__v_9_7_OBAAoAvxDxy8EAADWieADji5BDeibADHqzEASTs5BjkvyhyBBjy7k7pBABjkvylyBA5Bj2ps7yBBju6h_pBAs5BjhvuoyBBjy7knqBABjhvusyBAyDxyxFAAAB60FAtDxytEAACiBDgi5BDeibAAnAyDxyxFAADHqyGDNimGAAADN60FADD6nEABzmm55kBAApAByzEABZ") (by decide +kernel)
theorem r189 : batch 189 190 := oneBatch 189 (nTree "dHv__v_977_OxTAGNPAAbDeqsDADOy5BDby2BADZqeDj60FDmq4DDl6nEDHqrCBiuCADgquCDcqeAAAqwD2q0FAAATABqxFAFAB9gEABj4usRAAD3qxFAABJAAsAD3qzEAAdB94BBt4BAABl8EAPDQqrCAAAFADmy8EAD3qzEAAB1zBABqxFFAIADby2BADOy5BADl6nEBiuCACDRAMASAB19FABlWAB98FCABCDZADcibB60F") (nTree "dHv__v_977_OxTAFAMARfDe60FADjykHADry8EDWieADPymGDHqzEAADHqzEADjyxFDDqxFADry8EBieAeDf6xFADV6tEDD6nEAB9WABypGAeDf6xFAADC6tEBy8EAADty8EDWquCADC68EByxFAGANZADc68EADP6tEDty4GDpqmGAABqyDADlymGADg6nEDpypGABy8EADlymGADc6zEDg6nEDKieA") (by decide +kernel)
theorem r190 : batch 190 191 := oneBatch 190 (nTree "dHv__v_9-7_ONAAnuDx60FAAYAfDe6kHADW6mGDOy5BADCqtBBinBADOy5BADCqtBAikp5Bjh_k7sBBjh_kjK5Bjh_kjqBBjh_k3Ip5Bjh_k_sBBjh_knK5Bjh_knqBBjh_k7IAp5Bjh_k7sBBjh_kjK5Bjh_kjqBBjh_k3IADg6mGDcibAAAYADyytEADi6kHDCqbBieADg6mGABqzEAAfiDi6kHADv6nEDCq5BDDi2BBytEAakDi6mGAADCq5BDDieAADOy5BDPinBAADOytEADCqtBDxi2BAik5Bjh_k7sBBjh_kjK5Bjh_k_sBBjh_knKA5Bjh_k7sBBjh_kjK") (nTree "dHv__v_9-7_ONAAntyDxyxFAAaDcqyDABquCADBimGAADkytEACiRADB60FAAAkyD3i5BAAADBykHADJ68EDP6tEAApvADuyzEAAAGHsBl3BBrp-hzrBABrp-hnrBAB92BACiBDeibAADJqxFADBykHABrx1x9kBAAzDxytEAADeinEADHqzEAaDbquCADDqxFA5Br5p4htBBjy7k7oBASTs5BjkvypyBBju6hnqBABjkvytyBA5Bj2psrzBBju6hvqBAs5BjkvyxyBBjy7k7IABjkvy1yBAByzE") (by decide +kernel)
theorem r191 : batch 191 192 := oneBatch 191 (nTree "dHv__-__4y2JiTAGNPAAqDtq4DAADdqsDDDiyDAB6kHAAbDdqkHADPqhHAACDJAhAABtgGAABthBAbAoDyqhHAADb6kHBikHApAEADq60FDp6xFAAB1nDADL60FAHAcApDzikHAAADe6kHDa6hHDdyyDAACABAB6xFCARCBZADb6kHBy4D") (nTree "dHv__-__4y2JiTAFAMRAfDe60FAAnDqykHAADH6xFB6yGALDO6xFDC6tEADW6nEAhBjkntHBjkntHADry4GADDymGABtnDADjykHAB6yGAeDf6xFDV6tEADD6nEAhBjkvsHBjkvsHAByhHAeDf6xFADryyGADjyhHDCypGABlnDADjyhHDlyyGAAGANoDry4GADPypGAAAB6yGAZDa6tEAAB6yGAaDb6nEAAB64G") (by decide +kernel)
theorem r192 : batch 192 193 := oneBatch 192 (nTree "dHt__7_9o2_LBAAfADe6kHDa6hHAAnDt60FDp6xFAHDJiyDABqrCGADHqrCADrq4GBq4DAB0sC") (nTree "dHt__7_9o2_LBAAaAgjDi6yGAAAnDyq4GDpqyDAHDJqxFDZqpGAGALRAZiAvBjx1xpJBjx1xpJAvBrhn29HBrhn25GAvBjx1xtJBjx1xtJAABjkvs7FAZiAvBjx1xpJBjx1xpJAvBrhn2hIBrx109GAvBjx1xtJBjx1xtJABjx9miGAfDi6mGAADjyhHDDyyGAABjx1xpJAMARDe60FDtykHAADa6xFByhHALAGRAZAeiB9uFB9qFABttFABtoFABZAeiBtuFBtqFAB9sFAiB9rFB1pF") (by decide +kernel)
theorem r193 : batch 193 194 := oneBatch 193 (nTree "dHt_-7_9o2_LWIAEAnDt60FDp6xFAAAfADe6kHDa6hHAAeAAHDrihHAAGDHqpGlD3qhHAABliBAlD3ikHAABtiBADHqrCADrqkHlD3qhHAABsDAAGABqpGAB0NANAcD2ihHAARDtymGAABqpGACCBAD2qmGTDvqpGAABj4usNABqpG") (nTree "dHt_-7_9o2_LWIAHNDryyGADPymGBqxFABymGAARADjykHAGAfD2q8EADe60FDH6xFDg6mGAALZiAvBjx1xpJBjx1xpJAvBrpm5hIBrhn2lHAvBjx1xtJBjx1xtJZiAvBjx1xpJBjx1xpJAvBrhn2lIBrx10tHAvBjx1xtJBjx1xtJAfDi6mGD2q8EAABjx9miGAnDpyhHDyipGAAAjDi6xFAABjkvs7F") (by decide +kernel)
theorem r194 : batch 194 195 := oneBatch 194 (nTree "dHv_-___467LBAAejDi6hHAAntDu6xFDHyyGADDiuCDyy4GAADIy4GDCqkHADl6zEBypGADr6zEAADCqhHADIiuCaBjymtvGBj4mtzGAntDx6xFAADyypGAABy4DADl6zEADCqrCDIiuCAiABypGAB8DAvDx6zEAADCqhHABy4DAAGDHqrCADDiuCiDiy4DAAB0DADIiuCiABzx1zoJABjuqs_FAMhDiy4DAAnDu6xFAADCqrCDDiuCAADCqsDDfyyDDj6xFADr6zEBzx1zsJ") (nTree "dHv_-___467LBAAZAekDi6pGADlqrCADHqzEBqxFAApuD2qrCAAALDT6xFADCiyGABsMAB68EAfADsqxFDpquCAAADC68EAB1yDAafD2quCAAASAByhHABypGAAMRDT60FADjimGDCiyGBlpHATAByhHABrymtzGADjyhHDryyGAADC68ElABr80x3HABrn5myDAaAAfDi6mGALDnqzEADNykHDPymGAABykHACxZAADH6xFDD6zEB7hn5lBAAMADN60FDO6xFBymGABimG") (by decide +kernel)
theorem r195 : batch 195 196 := oneBatch 195 (nTree "dHv______y2NiTAGNPAAqDtq4DAB6xFAAhDeqsDDfyyDAADe6kHDf6hHDOy5BDPqtBBy2BAAbDdqkHASAD3ypGAAqrBlyBBluBABtuBABqhHACDJAhATAB1jGAB1xBAB1vEAJAqDpq5BAB60FADey4DDqi2BAB6hHAbDhqhHAqrBtrDB9pDABtqDABlrDHAQAArDuiyDDqi2BAAAhDey4DDfyyDAADe6kHDf6hHBy5BACBBADdyyGDhymGACARCBZADey4DDfyyDDay5BDby2BA") (nTree "dHv______y2NiTAFAMRfDe60FAAB6pGAAB6yGAeDf6xFADV6tEDD6nEAB6mGADvypGDJq0FAB64GAeDf6xFADryyGDPi0FADV6pGB6mGAAB64GAGANZADc68EADP6tEAB6pGADW6yGAAZADg6tEAAB64GAB6yGAaADc6zEDg6nEAAB64G") (by decide +kernel)
theorem r196 : batch 196 197 := oneBatch 196 (nTree "dHv_-____-7NiTAGJAZgDe64GAB6hHADNqbDOieAAvDt68EAB6xFAADf6yGABqsDANAbA2D2qkHAADhypGAqsBjjrs_RBjjrsjBABjjrs_RAA3D2yyGAAAABlQACDJATAsBrkn51jBBrhn5tRABjnx8iRAbADyqhHAASArBzkv4hkBBtoHABzhv4hgBABrpm5xYHAQADe64GAB6hHACBBA3D2yyGAAADhypGBjjrs_RCARCBZADf6hHBy5B") (nTree "dHv_-____-7NiTAFAMRfDe60FADjykHDmq8EAAALDO6xFAZDg6pGADC68EAB7kn5pSADty4GBypGAHDO6zEAZDe68EDg6pGAADty4GsB7kv49kBBjnx0zrBAZDe68EDg6pGAADty4GlB7hv4pBB7hn5lBAeDf6xFADV6tEDD6nEDyq8EDnqzEAABq8EAeDf6xFABqzEADWqxFADuibAGDN68EADkypGBixFAlv5Br4r4xIBjkvy1nB5Br80xjHBjkvy1nBAvBr4r4xIBr80xjHAGANAZDe68EAAB6mGADV6tEDW6nEDlymGAAaDf6zEAAB6pG") (by decide +kernel)
theorem r197 : batch 197 198 := oneBatch 197 (nTree "dHv_-____-_NPAAYAfiDi6kHAAnuDt60FAB6xFAB6xFoADr68EDCq5BABi2BAB6zEAjDi6hHAAAGnDq60FDp6xFAAB68EAB68EAeDi6hHAAADmq5BDni2BDNqbDOieDkqhHDlikHAAuxDx60FAABqeAAyDx6xFAAAB64GAAtDx6xFAAAB64G") (nTree "dHv_-____-_NPAAZekDi6pGAApDqqrCDuibAADpquCDIqtEDtieDOi8EAAApAGRXABy4GAAFAHfB1pBB9nBfBlpBBtnBAB9oBAB6xFASXAByyGAAfBtpBB1nBADb60FADjykHBqzEAASXABq0FABZADb60FB68EAAafADg6mGAGRDT68EAHB1oBBloBADD6zEDjyhHDIq8EBq0FAMDT60FDsq8EABtoBAB6zEAADkypGDlymGDmixFDni0FDNizEDOi8EAADuibADIqpGAGDN68EDkypGDmq0FAAlv5Brkn29JBrkn2xI5Br010xIBrt0ziHAvBrkn29JBr010xIAaAAfDi6mGADpquCDtieAADtieADHqmGAHDO6zEDlymGDnqxFAAlv5Brhn29JBrhn2xI5Brx10xIBrt0niHAvBrhn29JBrx10xIAALAFADN60FDO6xFDmq8EDnqzEAABRABlnB") (by decide +kernel)
theorem r198 : batch 198 199 := oneBatch 198 (nTree "dHt__7_9t2_PBAAfADe6kHDa6hHAAnDt60FDp6xFAHDJiyDDPi2BAGAqDtq4DDpq5BAABqrCAB86C") (nTree "dHt__7_9t2_PBAAaAgjDi6yGAAAnDyq4GDpqyDAHDJqxFDZqpGAGALRZiAoAvz5BjhvyxJBjhvy9H5Bjx1x9HBjhvy5GA5BjhvyxJBjhvy9HABjpu4pJAvBrhn2xJBrx109HAvz5Bjhvy1JBjhvypI5Bjx1xhIBjhvy9GA5Bjhvy1JBjhvypIAZvz5Bjx1x1JBjhvyhI5Bjx1xpIBjx1x9GA5Bjx1x1JBjhvyhIvz5Bjhvy5JBjhvytI5Bjx1xtIBjhvyxHA5Bjhvy5JBjhvytIAZiAvz5BjhvyxJBjhvy9H5Bjx1x9HBjhvy5GA5BjhvyxJBjhvy9HAvBrx101JBrx10pIAvz5Bjhvy1JBjhvypI5Bjx1xhIBjhvy9GA5Bjhvy1JBjhvypIABjkvytGAfDi6mGAADjyhHDDyyGARzBjhvyxJBjx1x9HzBjx1x1JBjx1xpIAMARDe60FDtykHAADa6xFDpyhHAALAGRAZAeioAB1vFABZABtrFABluFABlpFAeBloFBtnFAeiB1uFB1qFABltFAiB1sFBlqF") (by decide +kernel)
theorem r199 : batch 199 200 := oneBatch 199 (nTree "dHt__6_9t2_PbIAHNQDSiyDAAAcAhD2ihHAAGARDtq4GAABqhHABymGAAD3ikHAAGDkq4GAAB9nCACCBABq4GAPDQquCAAAcD3ikHAByyGAD3qyGB9hCALOADe6kHDa6hHDdyyDAACCRARDtq4GAADdqkHBqhHAIDQy2BAABq4G") (nTree "dHt__6_9t2_PbIAFARDe60FADH6xFDjykHDmitEAADa6xFADjyhHBq8EANDc6zEDryyGAAB6nE") (by decide +kernel)
theorem r200 : batch 200 201 := oneBatch 200 (nTree "dHv__-___6_O2AAYAfiDi6kHAAnuDt60FADl6nEDIy4GDOypGDCqhHAASDyypGADDiuCDNymGABq4DADtymGDvikHAADv6nEAAGDJq4DDNqbABieADOieAa5BjhnnzJBj5ps3J5Bjx9k_HBjt8hjIAlDiy2BAAnDq60FAADCqbDDieAADey4DADOy5BDjy4GABirCAuxDx60FAADg6mGABZAApzDx6nEAAABquCADsqrCBqbAADoieADtq4DBi4G") (nTree "dHv__-___6_O2AAZAgiDi64GADlibABq4DAAnDqq4DADWqyDDHqzEABy4GApDqqrCAADbquCAADpquCADlqrCADC6tEDI6nEBi0FAAaADi6yGAAHDni0FADNykHDHyhHDJyyGBymGADHqzEDNinEAAASADI60FDH6xFByyGABqyG") (by decide +kernel)
theorem r201 : batch 201 202 := oneBatch 201 (nTree "dHu__9_937_OOAAYAfiDi6kHAAnDq60FADCqkHDhypGAAMDsy8EAABieAeADhy5BAAGDJqsDADxi2BD0i8EAABjtpsvxBADxi2BDjy4GDlipGBytEADj60FADCq4DDwytEDDi4GAAxDx60FAAANDcq0FADlipGDoitEDPqxFAABib") (nTree "dHu__9_937_OOAAZAgiDi64GAADry8EDvytEDWquCAAeDi6pGAABy8EAvAnADuyxFACiRAARDT60FAAHBzpmnvhBBzpmnnhBADHqzEDNinEAAAnAByxFABZ") (by decide +kernel)
theorem r202 : batch 202 203 := oneBatch 202 (nTree "dHu__9_9z7_OCAAYAfiDi6kHAAnDq60FABqkHANDsq4DDrqkHAABimGAnxDx60FAADdy4GDOytEAANhABqsDABq4DADximGD0ipGDhikHABjtps7KAAuAAxDx60FAAANDcq0FADlipGDPqxFDoi8EAABibAAtDxq5BAAADgqxFBr0l5_tB") (nTree "dHu__9_9z7_OCAAZAgiDi64GAADry8EDWquCDZqmGAAeDi6pGAABy8EAvAAnADuyxFACiRAARDT60FAAHBzpmnzhBBzpmnrhBADHqzEAAAnAByxFABZ") (by decide +kernel)
theorem r203 : batch 203 204 := oneBatch 203 (nTree "dHu__8_937_OOAAYAfiDi6kHAAnDq60FADCqkHDhypGAAMDsy8EAABieAeADhy5BADjy4GDmytEAADj60FADCq4DDwytEDDi4GAAxDx60FAAANDcq0FADoitEDPqxFDli4GAABib") (nTree "dHu__8_937_OOAAZAgiDi64GAADry8EDvytEDWquCAAAxDxy8EAAADC6tEAB60FAvAnADuyxFACiRAARDT60FAAHBlVB7hn5hBADHqzEDNinEAAAnAByxFABZ") (by decide +kernel)
theorem r204 : batch 204 205 := oneBatch 204 (nTree "dHu_-9_937_OCAAYAfiDi6kHAAADrqkHADj60FDmq0FAAnxDx60FAADdy4GDOytEAANABqsDADvimGDwq5BAAAuAAxDx60FAAANDcq0FAABitEAAtDxq5BAAADgqxFB1gE") (nTree "dHu_-9_937_OCAAZAeADg6pGADtieDlibADT68EBqxFADry8EDvytEAAvAnADuyxFACiRAARDT60FAAHBtVB1UADHqzEDNinEAAAnAByxFABZ") (by decide +kernel)
theorem r205 : batch 205 206 := oneBatch 205 (nTree "dHu_-9_9z7_OCAAYAfiDi6kHAAADrqkHADj60FDmq0FAAnxDx60FAADdy4GDOytEAANABqsDABimGAAuAAxDx60FAAANDcq0FAABqxFAAtDxq5BAAADgqxFBtgE") (nTree "dHu_-9_9z7_OCAAZAeADg6pGADtieDlibADT68EBqxFADry8EADPypGDWquCDZqmGAAvAAnADuyxFACiRAARDT60FAAHB9UBtUADHqzEAAAnAByxFABZ") (by decide +kernel)
theorem r206 : batch 206 207 := oneBatch 206 (nTree "dHv__-_9_7_OCAAYAfiDi6kHAAnuDt60FADl6nEBy4GAADyypGDvikHD0i4GAADv6nEADJq4DDNqbBy8EAlDiy2BAADrqbAB60FAnxDx60FAADyy4GADJqsDDHquCAADl6nEDOytEADHqrCBiuCAzDx6nEAADJqkHDOytEABquCADJq4DDNqbDOytEDVqxFAAuAAxDx60FAADg6mGABq0FAAsD2qnEADvqrCDwqbAAB6nEAADi6mGABqb") (nTree "dHv__-_9_7_OCAAZAgiDi64GADlibADty8EDpyxFDwi0FAAAvDxy8EAADW6yGDHqzEASns5BssCBjy7k_HAB0nCs5BkqCBjy7krIAB0mCns5B8qCBjy7kjIABknCs5BkpCBjy7kvIABkmCAtDxytEAACiBADO6xFDW6yGDP6tEAAAxDxy8EADbquCDfieAAyDxyxFAADbquCAAaAAjDi6yGAAnDpyxFAAByzEACxZAARDT60FAHB9VB1VADD6nEAB7hn5pBAAyDxyzEAADB60FAABR") (by decide +kernel)
theorem r207 : batch 207 208 := oneBatch 207 (nTree "dHv__-_9-7_OfAAYAfiDi6kHAAnuDt60FADl6nEDDiuCBy4GAADyypGDvikHD0i4GAADv6nEADOytEADCqbDWitEA5BlhIBt_EADW6mGDOy5BDjymGADCqtBBinBAnxDx60FADhymGABy4GADl6nEDDiuCAAzDx6nEAADOytEADCqtBBikHADOytEADCqbAeAi5Bzx1n0JBj8s49K5Bzh_m4JBj8s49KABzh_msJAkDi6mGAAuDt60FADl6nEDDiuCAADCqxFAAuADx60FDCqnEDDitEAAABZ") (nTree "dHv__-_9-7_OfAAagDi6yGAAnDpyxFADlyzEADBykHDJqxFAB9vIADryzEABytEAApDxyzEDeibABquCAAtDxyxFADb6nEAADT6nEAGFDUqzEAABlwIABqzEAAvDxyzEAADe60FADHqzEASns5BksCBju6hjIABsnCs5B8pCBju6hvIABsmCns5B0qCBjy7knIAB8mCs5B8oCBjy7knJAB8lCAADeibAtDxytEAAADO6xFDC6tEA") (by decide +kernel)
theorem r208 : batch 208 209 := oneBatch 208 (nTree "9-f--6_f_8-PBAAVAZAgDe64GADW6yGBy5BABy5BAUaDc6yGDg6mGAAB6zEAaABinBAuBzzsugwBBzzsukwBAUADr6zEDL6nEDnynBAB64DAZAnDy64DAABqnBAB6yD") (nTree "9-f--6_f_8-PBAAPWYAfADe6kHADM6hHADmitEAB6xFADtykHADPymGBinBAMVAANADM6jDADT6nEABZAB6nEAANADHqnEABy4DABRAANDd6jDAABisDAYAeD2qjDADeinBADH6xFDIykHDkitBDmitEAADI60FDkqsDD3inBABrmm-swBAHAADI6nEAGAsABqnEABzk3zu0BABisDAABlkGAMXAnDqykHADi60FDmysDBqsDADRysDADDymGDHqnEAvBz5x0psBBztsy9oBAAYDa6hHDyitBAADD6jDAAQAYDa6hHAB6jDANDd6jDAABisDADUinEA") (by decide +kernel)
theorem r209 : batch 209 210 := oneBatch 209 (nTree "9-f--8_v_--OfTAFAMnuDtykHAAIDRytBABqtBACDRAr6Bjym29vBBzjznuT6Bjkn7slBBz4m-2BADmytBAB68EAAVqDtysDDpytBAAAADc64GDdy4DDhy5BAAcDhy2BAByuCAGABqtBAB7kn74lBAlAnDtymGADXypGAABjym21vBADvikHADiinBBitBAAqDtyuCADEytBAQDvisDAAB64GAHApDvikHAAKAfD2itBAAAB1jEABBAAsADp6tEBisDAAB64DCAJCCZAeDi6pGAAB64D") (nTree "9-f--8_v_--OfTAFALnDpyhHADnyjDDUitEADCyrCBqtEADQyjDDeinEADMitBBitEA2D2q0FDUitEAAPDS6sDADni0FABjzsytwBAQADnyyDVBjnk2rjBBjnk2rjBArBjx182OBztx8igBADninEADb60FDS6sDDrqhHDAinBAAHABi0FAAeDi6tED2qnEAABq0F") (by decide +kernel)
theorem r210 : batch 210 211 := oneBatch 210 (nTree "9-f---_v_-8OLIAEAWnuDx60FAADV64DADby2BBymGAAOAvDx68EAADYyuCAB64GATDhikHAABqjDAAVvDx68EAADV6rCDYyuCAABysDAB6nEAOAVDx68EAAZDj64DAB6rCADDitBDjymGByuCADlikHABisDAisAD3qjDAAADdy4DBykHAA3D3ikHAAABy4DAAXDxykHAADYymGAB8hC") (nTree "9-f---_v_-8OLIAGANAWiDi6sDADmy4DDrqkHADOyhHDKyjDBypGADrqkHADmy4DDHyrCAAA2D2qkHAAADoyrCADW6nEAADpypGDQyrCAAAQYAfDrqsDADi6kHADnyyDBitBADS6hHBitBAArwADuyjDABRAAB6jDADS6jDAB6nEAXAfDi6nEADUinBDni0FAADrqjDBinBAAYDeinBAABjjz0hG") (by decide +kernel)
theorem r211 : batch 211 212 := oneBatch 211 (nTree "9-f---_v_--OTAAPAWnDq60FADK68EDM6tEAAADRytBAB6nEADK68EDp6tEADV6pGDl6nEAAAOArDqynBD1yrCAADRytBDhypGAAB6pG") (nTree "9-f---_v_--OTAAPAGANAWDmy4DADPypGDQyrCAB6sDALDa6tEDpypGDoyrCAA2D2qkHAADUitBADD6nEAADb60FADlqjDDninEAADpypGDQyrCAAWYAfDi6kHADrqsDDMitBDlinBAADM6hHDlinBAAADuyhHABRAAMDb6nEADlqjDDnqxFBitBADuyjDADUqsDAAALTAeDi6tEAADnyjDAByhHAAByhHAD2qhHADU6xFDjyhHDnyjDAAD2q0FDUitEAAQDS6jDAArB9jEB0O") (by decide +kernel)
theorem r212 : batch 212 213 := oneBatch 212 (nTree "9-f---_Pb9-JSJAGARAXiDiq8EABqzEAEADR68EADW6yGB6zEAqwD2q0FADfytEAADfytEAcAjDiizEAAABMA6Bzknt9EBzknt5DADey4DADYyyDDmysDDuypGAAA6Bzym7gFBr7wniGAw2D2q0FAADPqxFAAACDJA6AAAmBtyGBlyGAAABFAADyqxFDzi0FAAAmB9xGBj5xziGArDzi0FADOi8EABBADfi8EADtysDAAAX6Bzkn59EBzkn55D6Bzym-gFBj7wziG") (nTree "9-f---_Pb9-JSJAGAPAiDi6sDAAqDsy4DAEADjy0FAABlxGAFAHABsvCAB8uCAB0wBADUqzEBqnEAAqDsy4DAAB6xFAEADqy0FADMyxFBqsDAXjDi6xFAAABMAD2qzEHAB6jDABjt0tOAAnDpyxFAADDyyDDHqnEAAQAjDi6jDAArDsyyDAAEDFyxFAABkvCABq8EAArDsyyDAB60FADT60FD2q8EAEDFyxFAABjt08OAAnDqy0FAADIqtEA") (by decide +kernel)
theorem r213 : batch 213 214 := oneBatch 213 (nTree "9-f---_Nb9-JDBANAXjDiizEABi8EArAD2ixFAADXypGDtymGAByjDAAtD26yDAADhymGAADfi8EAByjDADeqzEDfi8EA") (nTree "9-f---_Nb9-JDBAMAfsAD2qtEADT6nEAEAQDf6hHDuyxFAADe6kHAAqBjt0t2OBz5xtigBADf6jDByyDAAYABq8EAAB6sDAALeD2qzEAAAQDuyxFAAqBjn0tybBjn0t2bAQDS6hHAiBjnxzivBBrym-owBAvAADe6sDBjt0t2OAAB77wnmgBALAYAAejDi6xFAAByxFAAvD2qjDAAAGDV6tEAABlgEAADL6kHDf6jDByxFAAWAGADi6sDABj7wnqMAB9uGABZAQAAEADf6hHByxFABBAABj7wnqM") (by decide +kernel)
theorem r214 : batch 214 215 := oneBatch 214 (nTree "9-f---_t__8OfaAEAZAgAnDq64DAqABqnBADK68EDhymGAADsq0FD06rCAABinBAWnuDx60FAFAcDhymGD1yuCAAB9uECDZADbinBDlikHBisDADK68EABZAAUDx6nEAHADby2BBikHABttEADr68EBysDADDisDAAGAsADsqnEDeqjDAABymGAABikHCBBCDRABi8E") (nTree "9-f---_t__8OfaAEAYpDrqjDADMitBADeinBDwi0FADH6xFDb6nEAnBjhnnrJBjhnnvJAAWDi6hHDxyxFAADbqsDBitBAAQWDxyxFAANDd6sDAAB6tEABqkHALXDxyhHAAB6tEADL6sDByjDANAoDrqkHADi6sDDwi0FAB11HAAB18HABloIAFAXDi6xFDxyhHAAByjDAATADi6tEDxypGBi0FAB6sD") (by decide +kernel)
theorem r215 : batch 215 216 := oneBatch 215 (nTree "9-f__v_Ob9_NLIAEAOAVvDx68EAAAZDe64GADW6yGBy5BADf6yGDby2BAAUADYy2BB6zEAGDVqzEAAB6yDAZAguD264DAADPi2BAADJq0FDW6yDD1q2BAeBrjzxpJBrjzxtJAQDuiyDAABi2BAWABi2BABi0FAFAhADey4DADxysDAADni0FBi8EABysDCDJANABiyDABi4D") (nTree "9-f__v_Ob9_NLIAEAWAnDqy0FABqsDAAGDJy4DADg6tEADQ6yDABzpm-qwBAcAB6yDABRAanDzi2BAAAGDZiyDAAB6yDAAqD1iyDABqmGAADe60FBjhn2rwBAkAqD1iyDADi6uCBqmGADU60FB6sDAAqDsy4DAADU60FB6sD") (by decide +kernel)
theorem r216 : batch 216 217 := oneBatch 216 (nTree "9-f__v_-7ffPCBAIAVelDiy5BAAqDpytBAADDieAA0DxytBAD0qzEADf6yGDL6mGBqeAByrCAUADcqeADU6hHDL6mGDl6zEADp6xFBi0FABq2BAUAiArADwynEDuyrCAABqzEAHANAXABizEABiuCABirCAABr5psjkBArABynEABizE") (nTree "9-f__v_-7ffPCBAMXAYfDe60FADH6xFAAHTDW6nEADS6jDBymGABZAVWgBl9BB7xtsxTAB18BAgB7yz8wTB78syxBADH6xFAAnDtykHAADDymGAWBl8BB17BAAuDxykHAADg6tED0qnEDkihHAADYimGAAVADtysDDuyjDDLyrCAADUq8EBq0FAlAAUDf6yDADL6uCDxyjDDjimGADa6tEBqsDAB6sDAAjAEADLy0FDUqsDApy4Bj8suwyBBjyzz6I4Bjxtj7IBj8suiEABj8su0yBABBAABl7B") (by decide +kernel)
theorem r217 : batch 217 218 := oneBatch 217 (nTree "9-f_3v__7ffPMHAEAWYeDi6hHApvDz6jDADK6zEDV6rCAADL6nEDV6rCAAFABieABq2BAAOAgDi6yGAADmytBDDieBynEAD1qyDADb6mGBquCAAUgDi6yGADmyuCDuyrCDDisDADL6nED06rCABrpujnGADR6pGDL6mGDmyuCDuyrCAAB6pGAOAUDi6yGAAYDmytEADl6jDDDi5BBynEADDi5BDmyuCByrCADa6pGDb6mGBquCAFAXDiyxFAADmytED0i8EABynECCBABqyD") (nTree "9-f_3v__7ffPMHAHNWcAhDi6jDAADuyyDADLyrCByuCAATAXDi6nEAABysDADe60FABZAAMXADb6nEDsyuCADlymGADCypGDBqyGAAD0qtEADUqsDBqxFADuyjDDCyrCD2qxFABimGADb6nEADxyuCDBqzED0qnEABihHAAWntyDxyxFAAADL6sDDkqkHAAAhD2qyGADtykHAADLy0FDmysDAYeD2qzEAABjtsszHAD0quCABjzsy3DAAPuDxy0FAACiBADU60FDX6sDBimGADhihHABysDAAUwDxyjDADaqzEAB60FAADb60FDL6sDBypGADb60FDsysDAAB6sDAAUADsyrCADkypGABykHADmq0FD0qnEADUqsDBjns4xH") (by decide +kernel)
theorem r218 : batch 218 219 := oneBatch 218 (nTree "9-f_3v_-7ffPCBAIAVelDiy5BAAqDpytBAADDieAA0DxytBAD0qzEADf6yGDL6mGBqeAByrCAUADc6yGDL6mGADU6hHDl6zEBqzEABq2BAUAiArADwynEDuyrCAABqzEAHAANDcizEAABirCAAB1-BArABynEABizE") (nTree "9-f_3v_-7ffPCBAMXAYfDe60FAAHDP6nEAC2ZDY6jDAAALDsyjDAAVWgB98BB7xtstBABt8BAgB7yz8sBB78sy5BAALDsqzEAAAHDS6jDDlymGABykHAnDtykHAAAWB97BBt7BAAuDxykHAAD0qnEDkihHAADYimGAAVADtysDDuyjDDLyrCAADUq8EBq0FAlAAnD2qyGADuyhHDtimGAAAUDxyjDADL6sDBqsDAB6sDAAUAAPnDty0FAAAAB96BADUqsDpy4BtpIBjyzzmJ4BjxtjnJBj8su6EABtoIABB") (by decide +kernel)
theorem r219 : batch 219 220 := oneBatch 219 (nTree "9-f____4_8vNBAAVZAgiDi64GAqDpytBAABynBAlDiy5BAADq64DDp6yDAAeADhy5BBqnBABytBA0DxytBAAADby2BAB6yGAUABynBAGDZq2BDXqnBAAB6sD") (nTree "9-f____4_8vNBAAPWYAfiDi6kHADlinBABitBAAQjDi6hHAAAMDqykHAAByhHAB6mGAQeDi6hHAADkitBDti2BDlinBAADti2BDeinBAAUaAkDi6mGAADoijDADHypGDIymGBiyDACxZAAHVBz7wz-vBBz2xtulBVB7kn5hTB74z0tTAATXADvymGABRADC6sDAAB6sDAANDd6sDAAAHBz2x8ulBBz2x8qlBADg6tEBypGAUAaDb6mGADH6xFDtykHDkitBDDisDAAAMDqymGAADa6xFB6yDAGDZiyDDXijDAABqyGAMAXADjykHAAHTDvypGAADd6yDBzu6y2vBADi6tEBypGABqmGALAD0qmGAB6yDAADf6hHABjpuu6lB") (by decide +kernel)
theorem r220 : batch 220 221 := oneBatch 220 (nTree "9-f__9___9vNBAAVZAgiDi64GAADq64DDW6yDDmq2BAB68EAeADhy5BAHDoitBADyqkHDzihHADx68ELMPQBrkntnEBrkntnEABr4mn_CPQBrkntnEBjkvs5GABr4mn_CAPQBrpm2_CBrpm2_CABrhvs9BAoDyqkHADx68ELPBr0tsrFBrs7hnEPBrtxxnEBrr6m-CAqDyqxFAAABry74qJADk68EDuypGBymGAvxDx68EAADf6yGDby2BB6yDAA0DxytBAADb6sDAAAjDwi8EADiizEDzixFAMQBsrBB8qBQBkrBBjkv45GADQy2BBinBAUAaDc6yGAAcDhy2BAHDliyGDni2BDoitBAAoDyqkHALPBrym7yJBry74-HPBr2x8-HBru6y6GAqDyqxFAAABry74qJADPqtBDliyGDk6sDBypGADhy2BADni2BDV64DDmytEAAZAB64DABitB") (nTree "9-f__9___9vNBAAPWYAfiDi6kHAADqy0FDuyhHDYqyGAAxDxy0FADgi2BAAADM6hHDH6yDAB6sDAuAUAAzDxynEABiyDAANAHVBlNBtHVBlLB7knt3BABtEAAMDsysDABRADMyyDv0B02BBkuB0B80BBzuyz6GAAUADg6mGABZABysDAUAaDb6mGADH6xFDtykHDlynEDkitBAADqynEADU60FDH6tEDkytEDoyuCAAYADmq8EDYqyGDkitBDWi2BAAABqtEAMXYDb60FADH6xFDxykHADM6hHAALTDg6tEAADd6yDDsysDBtFAAAVDxysDAHaADoqtEglB7kn5xJB7kn59HlB70t49HB7kn55GAsB74m2pJB74m2pJAglB755kpFB7pmnlElB7tsjlEB7hnt9CADDyyDAglv0B7uyzkEB7uyzkE0B7uyzkEBzuyn6GAvB7ym-8CB7ym-8CAl0B7zsu8CB7zsu8CAB7kn59BADmysDDpqmGDoqnEAALADf6yDAB6tEABytE") (by decide +kernel)
theorem r221 : batch 221 222 := oneBatch 221 (nTree "9-b__9____vNQCANARDcq8EADhqtBAHDoitBAPDU6kHAyDxiyGALMQBjzk7-JBjj74yIQBjnx8yIBjkvshHAQBjzk7-JBjj74yIAB60FADU6hHAMuDxykHALBjzk7-JBjzk7-JAB68EADx68EABjnx8yIADUy0FAPuxDx60FALoqBtyHBluHABlwHAoBlyHB9vHAB6xFAB6xFAuDxykHALqB9xHB9tHABrzsrqDAB68EADFqtBACDJAhAkAs1B93IB1xH1BtyIBrkntzBAB9xBAABlqCAJADK64GADpq2BDqi5BDbitBAARADtqyGDui4GDfi8EAABl1H") (nTree "9-b__9____vNQCANAPDd6sDADg6tEACxZAEAFAHVB1PB1OVBtPB7kntzBAB9OAABlPADH6tEAHVDxysDADyqkHAaDni0FABqhHABqhHADnyyDDlymGAAVDxysDADyqkHAfgjlBtlHBtiHAB1kHjlB9kHB7hntpDABtkHAlBllHBliHAvDyqkHAgl0Bzhn59JBzhn5xIABzhn59Jl0Bzhn59JBzhn5xIABzhn59JADyq0FAl0Bzxt4xIBzuyniHABzxt4xIALAD0qnEAAADY6yDDmysDDnyjDAAAPADW6mGDkytEDlynEAAABtO") (by decide +kernel)
theorem r222 : batch 222 223 := oneBatch 222 (nTree "9-f_____39vNUJAEAZAguD264DAARDeq8EADRy5BDuypGAADSqtBDkqhHBqxFAqwD2q0FAADPqhHADK64GBq8EADK68EB6sDAfADk6sDDl6jDDoqnBAAAODk68EADu6zEBytBABi2BAfvD26sDAABizEAAcDhikHAABizEADnixFDlikHAAAbAhD2qkHAADeq8EDuypGADPqhHBytEAXDuiyGADiizEBytEABihH") (nTree "9-f_____39vNUJAFAMXfiDi60FADqykHDmysDAByhHADqykHADmysDDHyhHAAAxDxykHAAADM6hHB6xFAfDmq8EADYqyGDaqzEADL6sDDuyjDD0qmGAADQ6yDDmysDBqyGADpqyGDaqzEAAAQAWeDi6hHAByxFAByxFADkytEDWi2BDlinBAAPAB6kHABJ") (by decide +kernel)
theorem r223 : batch 223 224 := oneBatch 223 (nTree "9-b_____3_vNdAAZAesDrqnBAAPDj60FADDi5BADwynBADiqtBALBrkvsvVBr5xxvUADiq8EDwqzEADj6xFDDi5BALBr47hvUBru6m6TAAgDqi5BADM6xFDOiyGDU6jDAADhqtBAALDUyxFAPyDxiyGAMQBjzk7-JBjj74yIQBjnx8yIBjkvshHAB60FADR68EDu6xFDqynBAADUy0FDR68EDu6zEDqynBAAPDS6kHADK64GDk6sDDYitBAADR64GDr6sDABy0FAYAfDr6sDADi6kHDj60FADwynBAMQBjym7-JBjy74yIQBj2x8yIBjkv4hHAQDS6hHADK68EBytBABizEAAWDq60FABizEAB68E") (nTree "9-b_____3_vNdAAPUApuDvynEAAGDmy4DDXqkHAAB6jDAakDi6mGD3i2BAAADmy4DBqkHADJqhHAB6uCAfkDi6mGABytEADJqxFAADJqxFAB6uCAAYrDzqzEAADIq8EDMitBAGDX6sDDV6tEAAB74zzoBADbq8EDJqhHBinBAADJqkHABqnEANAvDyqkHADHqmGADRysDAHDY6jDDW6nEAAgl0Bz5x0xIBztknjHABjns41mBl0Brmm51mBBrmm51mBABjns41mBADRytEDHypGADyq0FAHDY6jDDW6nEAAl0Bz8k2jHBzzk-qDABjns41mBAtAAADY6yDDmysDDnyjDAABJ") (by decide +kernel)
theorem r224 : batch 224 225 := oneBatch 224 (nTree "9-b_____39vNgdAHKAdAgrDqi5BAADK6zEDk6sDDa6jDABitBAADeqzEADRy5BDr6zEB64DADoqnBADhqtBAALyDxiyGADU6sDAAB68EADR68EDu6zEDqynBAAAfDiinBDritBAArDwi2BAAMQBjym7-JBjy74yIQBj2x8yIBjkv4hHABytBADOizEABi2BASAdAlDuypGADmytEDeynEDoi8EAADmytEDnynEDoqzEAAADuiyGADiizEBytEACCBAsNAmB14GBl2GABttGAmB10GBtzGGAJAeDrqnBAAlDiqtBAnDy64DAADwytBALPB9sGBtsGPB1sGBlsGABq8EADNq8EDq64DAACBJADhypGABq8ECARCBZAVAB68EAB6sD") (nTree "9-b_____39vNgdAGALoDpqmGADoqnEADBqzEAB6jDADaqnEDeijDAAAPDtiyDAB6sDADRysDAHDY6jDDW6nEAAYDyq8EAAglv0Bz5x09IBzt5krH0Bzsz0rHBzryzuDAvBz5x09IBzsz0rHAl0Bz5x09IBzt5krHABz5x09IAHAMDbqtEADM6jDADti2BBinBAQDfisDADpqyGBqzEAAUDi6yDDxyjDAABqzEAAYADbq8EDpqyGBqzEADQ6yDDRysDA") (by decide +kernel)
theorem r225 : batch 225 226 := oneBatch 225 (nTree "9-f______9vNBAAVZAgiDi64GAqDpq2BAB68EADqynBDrqnBBqzEAlDiy5BAADq64DDp6yDAAeADhy5BDoqnBADyqkHDzihHADx68EALMPQB8hBBsfABsgBPQB8gBBjkvs5GAB8fAPQBshBB8eABrkv49CADuypGDtymGAAvxDx68EAADf6yGDby2BAAA0DxytBAADb6sDB6jDAAjDwi8EADiizEDzixFAADQy2BBinBAUAaDc6yGADl6zEADwynBDU6sDBqkHADhy2BDr6zEADnynBDV64DDmytEAAZADmq2BDoqnBDkqyGAAB6sD") (nTree "9-f______9vNBAAPWYAfiDi6kHADlinBADty0FDpyxFDHyjDDJyyDDIyuCBitBAAuDxy0FAADM6hHDH6xFDW6mGDmiyDAAQjDi6hHAADmysDByxFAB6mGAxDxy0FADgi2BAAQeDi6hHAAByxFABynEAuAUzDxynEAAaDb6mGAADCiyDAACiRAALAHVB1NB9HVB1LBlGAB1EAAMDsysDAAAHBtKB9IAB6sDAAUkDi6mGABysDABZABysDAUAaDb6mGADH6xFDtykHDlynEDkitBAADqynEADHyhHDkytEDoyuCAAYADmq8EDYqyGDnqzEDkitBDWi2BDlinBAAABqmGAMXYAfDi60FADqykHDmysDDMitBAADxykHADMitBAAuAVwDxysDADHqmGAcADD6jDAglB9rGB9nGlBtqGBtnGAsB9pGB0kBAAAB1FADH6tEDD6nEAglv0Bs4BBkvB0B81BBzuyn6GAvB82BBk1BAl0B03BBsuBAB7kn5xCABysDADmysDDpqmGAALAjDi6yDADuyjDDpqmGDoqnEADUqzEAADa6tEDxyjDDpqyGAABytE") (by decide +kernel)
theorem r226 : batch 226 227 := oneBatch 226 (nTree "9-b_______vNdAAZAgqDpq2BAB64DAAHDqi5BAB68EAeDrqnBADjykHDQynBDhqyGDeqzEAADL6kHBy0FADoqnBADhqtBAALDUyxFAPyDxiyGAMQBjzk7-JBjj74yIQBjnx8yIBjkvshHAB60FAyDx6zEAMBjzk7-JBjnx8yIADIykHB68EADUy0FAPyDx6zEAQBjzk7-JBjj74yIAB60FAyDx6xFABjzk7-JABykHAYAfDr6sDADi6kHAFADwytBADj60FAMQBjym7-JBjy74yIQBj2x8yIBjkv4hHAB60FAQDS6hHADK6yGDpytBBynBADQ6yGBizEAB6yG") (nTree "9-b_______vNdAAPUafkDi6mGAApDqynEADDqxFDti2BDUinBADHyjDBytEADpytEDIyuCDYisDAAADmq0FADKyjDDDyyDBqkHAFADH6yDADe6sDDyq0FAADJqxFAB6uCAuzDxynEAAADe6sDDH6uCDmiyDAAAB6jDAADJqhHAB6uCAAcnDzqyGAAMDmq8EADZqmGDVqnEDDqtEDMitBBijDADM6jDoDCypGAv0Bjsj21jBBr4ry1jB0Bjsj21jBBzuyziHADX6sDB6tEAMDbq8EABysDADCy4DDMyyDDrqhHBqzEAAYDzqzEAADJ6sDDP6tEDmysDDkytEDoyuCAANAvDyqkHADHqmGAHVDxysDAcDf6jDDlqhHAB6nEAB6nEADY6jDDW6nEDnyyDDlymGAAVDxysDAfgjlB74z09VBjns41mBAB74m2tVjlBrmm51mBBjns41mBABrmm51mBAlB78sytVBjns41mBAgl0Bzhn59JBzhn5xIABjns41mBl0Brmm51mBBrmm51mBABjns41mBADRytEDHypGADDymGDyq0FAl0Bzxt4xIBzuyniHABjns41mBAtFADY6yDDmysDDnyjDAABJAADBysDA") (by decide +kernel)
theorem r227 : batch 227 228 := oneBatch 227 (nTree "9-b______9vNBAAVZAgiDi64GAAqDpq2BAB68EADqynBDrqnBBqzEAlDiy5BAADq64DDp6yDAAAeADhy5BDoqnBALxDx68EAYDy6sDDz6jDAAMPQBjr6yiKBjr6y2IABjr6yiKPQBj7wz2IBjkvslHABj7wz2IAB6zEADxytBAPYDy6sDDz6jDAAQBjr6yiKBjr6y2IAYDy6sDDz6jDAABjr6yiKADuypGDtymGAAvxDx68EAADf6yGDby2BAAA0DxytBAADb6sDB6jDAAjDiizEDwi8EAB6yDADQy2BBinBAUAAaDc6yGADl6zEADhqtBDwynBDU6sDBqnBADhy2BDr6zEADnynBDV64DDmytEAAAZADmq2BDni5BBqnBAB6sD") (nTree "9-b______9vNBAALUchAjDi6yDAArDuyjDADLynEDpqyGDUqzEAADtysDDMyuCDWqtEAADpqyGADIysDDnyjDAAAeADg6tEACxZAHVBtNB1HVBtLBzhn51GADkypGABynEAwAAAyDxyjDADkqmGADe6sDDa6tEB6uCAADmq8EDaqzEABytEAAaAB6mGABRAMVAAqDsysDAGADg6tEAAHBlKB1IAB6nEADd6sDDvypGAAAYADmq8EDYqyGDnqzEDkitBDWi2BDlinBAAABqmGAGDX6sDDmy4DAABqyGAPafkDi6mGADtiyDDoijDADMyyDDqynEDUq8EAAAABq8EAADe6sDADxysDBi2BAuDxynEABiyDADtysDDSyyDDkytEDoyuCDUq8EAAMAVDxysDAYADbq8EDfitBAAHcDf6jDAAsB1pGBskBAglB1rGB1nGlBlqGBlnGAHDY6jDDW6nEDnyyDDlymGAAYDyq8EAAglv0Bzhn5hKBzhn51I0Bzxt41IBzuynmHAvBzhn5hKBzxt41IAl0Bzhn5hKBzhn51IABzhn5hKAAB1D") (by decide +kernel)
theorem r228 : batch 228 229 := oneBatch 228 (nTree "9-f____-f_7LCBANXgiDiq8EAsD0qzEArDuyrCAHDsixFAAAB68EAB68EADtysDDHyhHBiyGADuiyGDyq0FDWixFDIipGDtqyGAAqAD2q0FAADDizEDkqyGAB6yGAAuD264DAAB6yGAAHpDuiyGADk68EDa6rCDoi8EAAVDt68EDp6tEAADp6xFDsiyDADhypGDeqzEBi8EAUDu6zEADk68EDa6rCDeqzEAABy4DAVADey4DDtysDAADyq0FDnyrCADW6yDBqmGAi0AD0qzEAAADj64DADR68EDQ6zEByrCAADRy4DADjyhHByjDALAVDxysDABqmGADjyhHDnyjDD0qnEAADA68EDuypGD0qyGA") (nTree "9-f____-f_7LCBAMXYfAiDi60FADninEADPymGDyq8EDJqhHDtimGDLijDDMisDAAqDsq8EAAABy0FAALAAeDi6xFAABitEAC3ZAAQAHiBtwDB9uDiBtvDBluDABltDAALATkDi6tEADkypGDYqyGBixFADty0FDkypGDdqyGDoijDAAPDvijDAADd6yDBimGAPWDi6sDABy0FAAAB1tDTAAHDi6jDDlymGABihHADhihHAAAkDyixFADYqyGDnqzEDLiyDAAB6sDALAUjDi6yDADjqyGDlqhHDUqzEDtiuCAADjqyGDaqzEADL6mGDrqsDDPixFBinEAB6sDAoADvihHDzimGABBADEynEDUqjDBikH") (by decide +kernel)
theorem r229 : batch 229 230 := oneBatch 229 (nTree "9-f_3___f_7LSBAEAVoDt68EADl6zEADXypGDfi8EAAAUDu6zEADc64DDa6rCDUytEDeqzEDYyuCDgqyDAADc64GDuyhHADIy4DDUyxFB6pGADc6yGDl6zEAALDUyxFDYyyDDPqtEDLquCDpyhHDsyjDAA0D3i8EAAAPYBjn54qBBjn54qBYBjn54qBBjn54qBALAXDuyhHADiyxFAGAD0qmGDmqyDATcBj554-EBjt5y6DcBj-4h7DBjn5m2CADsysDBytEAbDey4DADYyyDBquCAByyDABq8E") (nTree "9-f_3___f_7LSBAMXYfAiDi60FADninEADPymGByuCAAqDsq8EAAAEDF6hHDE6mGAADY6jDDP6nEy4Bjkn5xIBjuyziH4BjtsjjHBjzsuqDADPypGADuyyDByrCAADkytEADJy4DByxFAAPuDty0FADMyxFDlynEAADMyxFAGADJ6sDDkihHDoijDAABRAHDi6nEDlymGADpyxFDsyuCBihHAtDuyxFDRytEDHypGDcqyDD0quCAAlD3ihHAAVgB7kn59EB7kn55DgB74m25DB7kn51CAGAPDe6sDDoyrCABy4DADyihHAB6hHADMyuCAB6kHANAQDuyyDADi6jDDpqyGBqhHABqhHADlikHAByxF") (by decide +kernel)
theorem r230 : batch 230 231 := oneBatch 230 (nTree "9-f_3__-f_7LCBANXgiDiq8EAAsD0qzEArDuyrCAHEDG68EAABysDAB68EADtysDDHyhHBiyGADuiyGDyq0FDIipGDtqyGAAqAD2q0FAADDizEDkqyGAB6yGAAuD264DAADW6yGDM6pGBypGAAHpDuiyGADk68EDa6rCDoi8EAAVDt68EADHyhHDhypGBqzEA0D3i8EAADHyjDAAUDu6zEADk68EDa6rCDeqzEAABy4DAVADey4DDtysDAADyq0FDnyrCABqmGAi0AD0qzEAAADj64DADR68EDQ6zEByrCAADRy4DADjyhHByjDALAVDxysDABqmGADjyhHDnyjDD0qnEAADA68EDuypGD0qyGA") (nTree "9-f_3__-f_7LCBAMXYfAiDi60FADninEADPymGDyq8EDJqhHDtimGDLijDBisDAqDsq8EAAABy0FAAWAAeDi6hHAATDkypGABy4DADty4DByrCAC3ZAAHiBlwDB1uDiBlvDB9tDAANPWAhDi6sDADty0FDlynEDoijDAADty0FDoijDAB6mGAB6mGATAHDi6nEDlymGABihHALDpypGAADhihHAAAB1sDADkypGADqy0FDQyrCABijDAozDyihHADL6sDDYqyGDnqzEAAAAcDjqyGABq8EADyq8EBqzEAAWDxy4DAADUq8EDYqyGDDi0FAAlAnxDzimGAAAsDvisDABBADe6sDB6jDADPihHDoijDAADeinEADW6mGDrqsDAAAozDxypGAABqyGADSy4DDQyrCBqyG") (by decide +kernel)
theorem r231 : batch 231 232 := oneBatch 231 (nTree "9-f_39_v_93LCAAQAVeDi6pGAATDmqxFABqhHADmqyDDYisDADq64DDuypGAAAHTXDiinEAAB64DADmqyDDni4DDYisDAAgAnDy64DAAADHqtEAByuCADHqtEAYADhypGDwytEByuCAABtDAnADq64DAALqDtysDDJq0FAADhypGAABy4DADIy4DA") (nTree "9-f_39_v_93LCAAPAWnAuDxy0FADbqsDADJ6sDDM6hHBqyDAiDi6kHAADMyxFDPypGBqsDAANDd6sDAB6mGABijDAfDpquCAB6mGADpytEDlqjDAByrCAQAYAeDi6hHAAByxFAAyAByjDABZAYADaqjDABJADHyjDA") (by decide +kernel)
theorem r232 : batch 232 233 := oneBatch 232 (nTree "9-b_39_v__3LBAAMXAYfiDiy0FAAAnDq60FDuyhHAADsysDADfytEDgqyDAAAeDi6hHAADjykHDmysDDDimGAAuxDxykHAADdy4DB64DAADR6pGDHqtEDDinEADc64DDhypGAAAHDiinEABysDADdy4DB6pGAVADXy4DAByyDAcDmyuCAB64DADj64DDlipGDmytEBi4DALAUADfyyDADjymGAGAs1Bs7CB8nC1Bk7CBklCABkMADj60FAAQABytEABkEAQDg6pGAAB64D") (nTree "9-b_39_v__3LBAAPAQAVtDxytEADb6mGADjqyDDlqjDDninEAAADb6mGADlynEAByjDAUDi6mGAABquCAAUAuDxynEAAADd6sDDyihHDoijDABqjDABinEAC2RDCypGAALrwyDxyjDAADUqjDBqnEAADzqyDAHVBs6BB85BVBk6BB05BAsADUqjDBqnEABZANAgD2q0FAADDyyDDUinEAABqjD") (by decide +kernel)
theorem r233 : batch 233 234 := oneBatch 233 (nTree "9-b_39_v_93LCAAQAVeDi6pGAAAgADq64DADDi4DADmysDBypGAFADmysDDDimGDuypGBymGABi4DAAHTADHqtEBinEAB64DADHqtEAPA5D3yuCAAgADj64DAAABlDADc64DDhypGDUytEAAnADq64DAALqDtysDADdy4DBypGADhypGAABy4DADIy4DA") (nTree "9-b_39_v_93LCAANAPAhiDi6sDAADMytEBypGAqDxy4DAADWquCDoqnEABqsDADxypGDeijDAALHrwyDxyyDAACiJDcqyDDaqnEAADcqyDAAAsADcqyDDUqjDBqnEABZAAeDsqnEABqyDABqyDAAgD2qyDAADDyyDBinEALADaqnEAC3JDkqsDDWqyDAAaDkquCAABqjD") (by decide +kernel)
theorem r234 : batch 234 235 := oneBatch 234 (nTree "9-ff_9_e_93LCBAMAViDiy4DAANDkqkHABq0FADkqmGDWitEADq64DBypGAAlAnDyypGAAAoDp6uCAADJqsDDg6mGAAAHDWinEAB64DADLqsDAYADc64DDr6sDB6uCAAB9CAnADuypGAAALAgD264DAABi0FAB64DADMi4DA") (nTree "9-ff_9_e_93LCBAMAXYAiDi60FAADqykHADmysDAAADH6yDAAHpABynEABZABynEAjDtiuCAB6yDADtysDDninEAEDEynEAABqnEAYADmitEDeinEABBAAPDxynEABiyDAAB6tE") (by decide +kernel)
theorem r235 : batch 235 236 := oneBatch 235 (nTree "9-bf_9_e__3LMCAHkr5D3i4DAAANDSiyDAAAEADW6mGDk6tEDq64DB9jBAAAlADyypGABqmGADUy0FDRy4DDWinEAAAhAiDiqsDAAAsDsitEAAAAB9hBADxiyDAAADj6yDAsBkoCBj8k-oGAAntDx6xFAADy64DDz6yDAAADUy0FDRy4DDLqsDBypGAAiDiy0FAAB6tE") (nTree "9-bf_9_e__3LMCALANAgADyq0FADoqnEADg6tEDYikHADxy4DDNinEAAAeDi6tEAABixFAeA4D2qnEAAAAFADf6yDDtysDDninEBtpDAADBitEBiyDAEAPuDxynEAADUinEABimGAHuDxymGAADhimGDUinEDWi0FDfisDAAADzimGAAVBs-BBz4jnrGAcADPymGDzqhHAABB") (by decide +kernel)
theorem r236 : batch 236 237 := oneBatch 236 (nTree "9-bf_9_e_93LnBAMAVbAiDiy4DAAAEADq64DDk6sDDW6yDABiyDAADuypGAABryu43RAHAaADiinEBitEABiyDCARAB6mGAAHNADsiyDAADLqsDDgi4DAAB64DAPUADg6mGADCqsDAADk6uCAAtA4D26uCAAnADhypGAAABz2xzqhBADc64DDU6sDDhypGAAbAnADuypGAAALAgD264DAAABzm28qhBAB64DADMi4DAAAQABiyDAB6yD") (nTree "9-bf_9_e_93LnBAYAiA0D3inEAAAcDd6yDAAAEADlqjDABry-pqhBAB1jBAAcAlD3imGAABysDACxBDmitEAAAPUDxynEAADg6tEDoqnEADd6yDBiuCAAMABiuCABRADH6tEA") (by decide +kernel)
theorem r237 : batch 237 238 := oneBatch 237 (nTree "9-b__9_u__7LCAAOAVgiDi64GAADr68EDIysDDM6tEDj64DABqyGAAQeDi6pGAAB68EADx68EADhqyGDoi8EAAgnDy64DADW6yDDhqyGAAUADJq8EB6hHAD0qyGDDi4DAADU6hHADDijDDp6xFADhypGAAQAWDx6xFADa6hHAAB6pGADc6yDABipG") (nTree "9-b__9_u__7LCAANAPAhiDi6sDAABy4DADxy4DDyihHDgiyDADlqjDDoijDAALAeDi6tEAABixFAA0ABqjDABZAYfAoDyqsDADlqjDBiyDADaqjDABJAFDK6yDAAB6uCAAPDvijDAAAB6yD") (by decide +kernel)
theorem r238 : batch 238 239 := oneBatch 238 (nTree "9-b_39_v__7LCAAOAVgiDi64GAADr68EDj64DADIysDAQABytEAB9iBAAeDi6pGAAB68EAUADU6hHDc6yGADHyyDDDijDAPAlD3ypGAABtkBADhypGAADj64DDmytED0qyGAAguADy64DAADgqyDADdipGAsvB1nHB1mHABrn5p4IAADS6hHB6pGAAeDi6hHAADDi4DA") (nTree "9-b_39_v__7LCAANAPAhiDi6sDAADMytEBypGADyihHADxy4DDWqyDDoijDABqjDALHrwyDxyyDAACiJDcqyDABqyGADcqyDDYqhHBi0FAAgnABqyDABZADUq8EBqyGAYeAA3D2qjDAAByjDAABqyDADcqyDDdqyGAAYfD2q8EAADDyyDAB9zDADcqyDADDqhHAVlAB7tsj1EAB7hntxDAABz5h2nGAYfAoDyqsDADWqyDDlqjDBijDADaqjDABJADMytEDLyrCAAAPDvijDAAByjD") (by decide +kernel)
theorem r239 : batch 239 240 := oneBatch 239 (nTree "9-b_39_u__7LCAAOAVgiDi64GAADr68EDIysDDj64DAlD3qyGAAAB1iBAAeDi6pGAAB68EAUADU6hHDc6yGADDijDALDpyhHAADhypGAADj64DD0qyGABi4DAguADy64DAAAAHAQDf6hHAADdipGsvBtnHBtmHABrn5pkJAB6hHAADS6hHB6pGAAeDi6hHAADDi4DA") (nTree "9-b_39_u__7LCAANAPAhiDi6sDAABy4DADxy4DDyihHADlqjDDoijDAALAHr0ADzi0FAAFAByjDABtzDAABqyGADdqyGADUq8EVBt8HBl8HAYeAA3D2qjDAAByjDAAB17HADdqyGAByjDAApABqjDABZAYfAoDyqsDADlqjDBijDADaqjDABJADLyrCAAAPDvijDAADHyjDA") (by decide +kernel)
theorem r240 : batch 240 241 := oneBatch 240 (nTree "9-ff_9_-_9_LBAAVZAgiDi64GAADq64DDJq0FDW6yDADk68EBypGAQeDi6pGAADk68EDuypGADPi0FBi8EAXDxiyGADb6mGDhi4GDoi8EAABy4DAvxDx68EAADb6sDAAAfD26sDADM6tEAB6yGAB6yGADM6tEADb6uCADQ6yGBizEAUAaDc6yGADDijDDL6mGADyqkHDp6uCAADJijDAD264DADhypGDni4DAAZAB64DAB6uC") (nTree "9-ff_9_-_9_LBAAMAXYAiDi60FAADqy0FBysDALAUDi6yDAABysDAA5ABijDABZAjDtiuCAB6yDADtysDD2q8EDninEABynEAPWnAxDxy0FADmitEDeinEAAADM6hHB6xFAAUAAzDxynEDoijDADH6tEBiyDABiyDABRADuyjDDlynEAAYDzinEAAAB6tE") (by decide +kernel)
theorem r241 : batch 241 242 := oneBatch 241 (nTree "9-b__9_u_3_LCAAOAVgiDi64GAADr68EDIysDDM6tEADj60FBqyGAAQeDi6pGAADjykHB68EADx68EADhqyGDoi8EAAXADUy0FDcq8EADDijDDtykHDp6xFAADj64DD0qyGDni4DDYisDAAQAWDx6xFADa6hHAAB6pGAgD26yDAAB60FADL60FBipG") (nTree "9-b__9_u_3_LCAANAPAhiDi6sDAABy4DADxy4DDyihHDgiyDABqjDALAeDi6tEAABixFAA0ADlqjDAABZAYfoA2D2qsDADmiyDDeijDAAADW6mGB6uCAAeD2qjDAADY6yDDnyjDBitEABJABqjDAAPDvijDAAAB6yD") (by decide +kernel)
theorem r242 : batch 242 243 := oneBatch 242 (nTree "9-bf_9_-___LCBANAgiDiq8EAAAHpvDuiyGAD0ipGAEDG60FAAB8bADHqmGBipGAAnDq60FDu6xFDz6yDAAB68EAEAnDq60FDu6xFDz6yDAADr68EDv6tED06uCAABypGAAPhADU6kHDRy4DBqsDADj60FDk68EDoi8EAADR6pGDp6uCADUy0FDDijDADhypGAAnyDyypGABqyGAAMDdy4DAADA64GD0qyGAAAoAD0qyGADb6sDAABi4G") (nTree "9-bf_9_-___LCBALAMAVxDxysDADf6yDAB6tEAADf6yDADnyjDDoyrCD2q8EDPihHAAAUDi6yDAABq8EAkDyixFAB6tEADyq0FBqzEAMAHpuADvymGDzqhHAAEAVgBk8BBk7BgB07BB78sy7GAB06BACiBDhihHAAAlADUinEDgi0FDLijDDfisDAABZAAYiDzinEAADvihHAVgB87BB86BgBs7BB7zsuwCADvihHDzimGAADvihHBimGAYADeinEABBABynE") (by decide +kernel)
theorem r243 : batch 243 244 := oneBatch 243 (nTree "9-bf_9_-_3_LCBANAgiDiq8EAAAEAnDq60FDuyhHAADr68ED0qmGAAHABipGABypGAAPhADU6kHDRy4DBqsDADj60FDk68EDui4GDoi8EAADR6pGDp6uCADUy0FDDijDADhypGAAnyDyypGABqyGADkqyGDWi8EAAAoAD0qyGADb6sDAABi4G") (nTree "9-bf_9_-_3_LCBALAMAVxDxysDADf6yDAB6tEAADf6yDADnyjDDoyrCD2q8EDPihHAAAUDi6yDAABq8EAkDyixFAB6tEADyq0FDoijDADxy4DAAABqjDAMAHpAvD2qhHAACiBDhihHDgi0FAAAsADhihHDLijDBisDABZAAPiDvijDAADUqjDAVgB19HBr0l7qGgBt9HBr0l7qGADvihHAABihHAPADeijDABBABqjD") (by decide +kernel)
theorem r244 : batch 244 245 := oneBatch 244 (nTree "9-bf_9_-_9_LBAAVZAgiDi64GAADq64DDW6yDADk68EBiyGAAQeDi6pGAADk68EDuypGABi8EADxiyGADb6mGDhi4GDoi8EAAvxDx68EAADb6sDAAAfD26sDADM6tEAB6yGAB6yGADM6tEADiizEDb6uCAAUAADDijDADcq8EDLqsDADp6uCADU6sDDhypGAAAZAB64DAB6uC") (nTree "9-bf_9_-_9_LBAALAMAVxDxysDADf6yDABq8EAD2qyGADf6yDADnyjDDlynEAAUDi6yDAABiuCAUAyDxyjDAAADg6tEADUqzEDoqnEAADUqzEAAC3RDCy4DAAPpuADvynEADUqjDAADUinEBijDAsADUinEBijDABZAAcAAlD3imGAADDymGBqjDADlqjDBinE") (by decide +kernel)
theorem r245 : batch 245 246 := oneBatch 245 (nTree "9-bf_9_u_3_LCAAOAVgiDi64GAADr68EDM6tEADj60FBipGAAQeDi6pGAAB68EADx68EADhqyGDoi8EAAXADUy0FDcq8EDDijDADp6xFADL60FDhypGAADj64DD0qyGDni4DAAQAWDx6xFADa6hHAAB6pGAD2ipGAAB60F") (nTree "9-bf_9_u_3_LCAALANAg2D2q0FADg6tEABy4DAADg6tEDxy4DABqjDAeDi6tEAABixFAPAUDxyrCAADBq8EBiyDAFAB6yDABJAPApAuDxynEAABijDABijDAApABqjDABZ") (by decide +kernel)
theorem r246 : batch 246 247 := oneBatch 246 (nTree "9-f_39_v_9_LMAAOAUADc6yGADR6pGAHDYijDDPinEDliyGABypGADHyyDAPAlD3qyGAAABllBADhypGDUytEBqxFAcDmyuCADuypGDPqhHBymGADq64DDuypGDmytEDPi0FAAZAeDi6pGAADPqxFAACDZADSijDDbinEDlikHBi0F") (nTree "9-f_39_v_9_LMAAWYAeDi6hHAADuyxFADLy0FDkytEAAAPAUDi6mGAABytEAA4ABqnEABZAUADb6mGDpytEADlynEADCyrCDBqzEAAD0quCADUqsDDjqyDA") (by decide +kernel)
theorem r247 : batch 247 248 := oneBatch 247 (nTree "9-f_39_r_9_LLHAEAOAVvDx68EAAZDc64GADIy4DDYyyDDM6pGDPqtEBqyGADfyyDDlihHBymGAZAiDi64GAABimGAByuCAUADc6yGADYyyDADPqtEDliyGBypGAcDmyuCAB64DAB64DAQAB6pGABimGATXDgqtEACBJDyqhHDNqyGAADyqhHD0qyGAAMADdirCADmqyDADuypGBymGAByyD") (nTree "9-f_39_r_9_LLHAGATXtDxypGAADd6sDD0qnEBijDAAWDb6kHADJ6sDDM6hHBy0FADb6mGDlynEByrCADeijDADYqyGD0qmGABqyDAqDxy4DADeijDAADeijDADuyhHDAytEAAAWnAADb6kHADM6hHDxy0FDpqyDDninEAAADMytEABRAUADb6mGDpytEADlynEDninEAABquC") (by decide +kernel)
theorem r248 : batch 248 249 := oneBatch 248 (nTree "9-ff39___9_LMHAEAOAUADc6yGADYyyDDR6pGDL6mGAAYADuypGDmytEADr68EDPqhHD0qyGAAAHDoi8EAAB68EAeDi6pGAABqhHANASDTizEADXy4DByyDABqsDABqtE") (nTree "9-ff39___9_LMHAEAWYAeDi6hHAADuyxFADLy0FDkytEAAAtAVwDxysDAAADoqnEAPgBkqBB8mBgBsoBBklBADvytEAGAAHgBs0BB0yBgB8zBBkyBAABkwBADsyjDAAPDvynEAHgBkzBB0xBgB7-4ykEB7nsr8CABypGAArAByjDABZAVAoDpytEADlynEADCyrCDIyuCDBqzEAADqynEDsyrCAAAnDzqyDAAABqtEAcAswzDxyuCAD0qtEBisDAD2qtEAADmy4DDnyyDAADvisDAAFAB60FAB0zBAAXDxypGAAFAB60FAB8nBADty4DDuyyDAAByhH") (by decide +kernel)
theorem r249 : batch 249 250 := oneBatch 249 (nTree "9-ff39_v_9_LBAAVZAgiDi64GAADr68EDq64DAAAeDi6pGAAB68EAvDx68EAADfyyDABihHAAUDi6yGAABi8EAUADc6yGDHyyDADDijDAPAlD3qyGAAAB9kBADhypGDUytEBqxFAZAB64DABi8E") (nTree "9-ff39_v_9_LBAAMAXYAiDi60FAADqy0FDuyhHDMytEDWqyDBqyGAALUAArAwDxyjDADoqnEAgB0pBBsmBADRytEDPypGDLynEAAAsABytEABZABytEAAVDxytEADoijDAgB8oBB0lBABy4DAUArDuyjDADU6hHDLy0FAAQADU6hHABytEABy0FAnDzqyDAAABqtEAPAWnDxy0FADcqyDDeinEAAA1DQynEABRAAADoqnEB0jBADuyjDDpytEDlynEBqzEALDsyjDAAB6hH") (by decide +kernel)
theorem r250 : batch 250 251 := oneBatch 250 (nTree "9-ff39_7_9_LQDAEAOAVZDc64GADIy4DDM6pGDL6mGAAxDx68EADb6sDDfytEAAfD26sDADfyyDAAB6yGADc6yGDHyyDDL6mGDPinEAAaDg6mGAAovD26sDAAABqhHAB64DAD264DABllEAFAcDdyyDAABiyGCCBABquC") (nTree "9-ff39_7_9_LQDAFAMAXDU60FAAuAPzDxynEADoqtEAADsqtEAADxymGADoqtEAAsABytEABZAQDvyuCADnyyDD2qtEADCy4DBimGADCyrCDtimGDninEABynEAYAA0D3inEAAAAEADS6hHDpqyDADlynEBlkBAByhHAAPADxynEDoijDAABqnEAaAsAWDxyyDAD0qtEBisDAByuCAAEAB6hHABypGABy0F") (by decide +kernel)
theorem r251 : batch 251 252 := oneBatch 251 (nTree "9-ff39_r_9_LJCAgq2D2q0FAATDgqxFABqhHAADRy4DDuypGDfytEAAAkAA5D3qyDAAAHDRirCADF6yGDHyyDBinEADR64GDF6yGDHyyDAADNqyGABJAAnADuypGDPqhHD0qyGAEDG68EAABy4DADDi4GADR64GB6yGAAVeDi6pGAAATDmqxFAB68EAB68EAADHyyDAHDPinEDliyGABypGA0ADyqxFABqyGAAB1kB") (nTree "9-ff39_r_9_LJCALeA4D2qnEAAPDvyrCAAADT60FDninEAB6hHAADxyrCABijDAAaAgD2qyDAADuyxFADLy0FDkytEAACxJDBqyGAAYAiDi60FAABy4DAAWDxy4DADDqtEBijDABytE") (by decide +kernel)
theorem r252 : batch 252 253 := oneBatch 252 (nTree "9-ff39_-_9_LIHAGAo4D2qmGAATDvqhHADJqsDDNqyGAB6pGABq8EAAN2D2qkHAAARDTq8EAABqsDADiinEADq64DDU6sDBqhHAANgD2q0FAADSqsDADK64GDNq8EB6pGABqsDAuD264DAAaDg6mGAAODR64GAAB9kEAaADiinEABi0FAAiDi64GAABtjBAHAaABi8EAB6sDCARAUDi6yGAAB68E") (nTree "9-ff39_-_9_LIHAFAYAD2q8EAADT60FDtimGDninEADCyrCADM6hHDEynEAAAVDxysDAAADoqnEAPgB8pBB0mBgBkoBB8kBAUDxyjDAAABisDAeAAszDxyrCAD0qnEBijDADJy4DD2qnEAAB6hHAWDxy4DAAEAB6hHAB0nBABypGAATABypGABJ") (by decide +kernel)
theorem r253 : batch 253 254 := oneBatch 253 (nTree "9-f_3__PbV7MmMAHSAdDhi4GADyqxFBqzEABi8EADZi4DAAAFADtyuCADRytBDUytEDXyrCACCZADc64DBqxF") (nTree "9-f_3__PbV7MmMAEAWAnDpyxFADi6hHDLy0FDbqsDAADbquCAAUADb6mGAAFAGAHilBjnxxnuBBjp-m6aABjpm27ailBtxDBjp-miaABjpm2zaABjsj29iBABj8k59iBABquCANArDsyyDADi6jDAFAGABr4m5tjBABr4ry9bABz01x9bADUq8EBqtEAMAB6nEABB") (by decide +kernel)
theorem r254 : batch 254 255 := oneBatch 254 (nTree "9-f_3__ObV7MCBANXgiDiq8EADDi4GABqzEAJAlDiqeAAB68EAD2q0FADhypGAAAHDhi4GADRieBqzEADeqzEADRy5BBypGAVADey4DDtysDDEytBAADyq0FD1q2BBqyGAi4D3qzEAAAB64GAlABypGADIysDDEytBDGieDFq2BA") (nTree "9-f_3__ObV7MCBAMXYAfAiDi60FAAqDsq8EAAABy0FAqDsq8EAAABy0FAAWAAeDi6hHAAPDty4DAAHBjn00zYBjn00rYAAHilBjnxxruBBjp-m-aABjpm2_ailB1vDBjp-m6FAB78sy9SAANPAAWDxy4DAAB6mGAAHQADi6jDABrnknvYABZAVglmBrnknrYBrnknrYABjk_4GAlBrxl7uNBjk_4GAglBrnknrYBjk_4GlBrxl7uNBjk_4GAAaADi6nEABjrq4zYAUBznxtytBBzpm2raAPAWDxy4DAAAYDyq8EAAHBjrq4zYBjrq4rYAADa6hHABq8EANAPAWDxy4DAAAB6mGAAQADi6jDABjn00zYAeBr7ouytBBrmm5raAEAPABy0FADU6hHBrnknrXABB") (by decide +kernel)
theorem r255 : batch 255 256 := oneBatch 255 (nTree "9-f____Ob9_NaBAIAVbAlDiy5BAoDt68EAAB6zEAgiDi64GAAB68EADIy4DDDieBqzEAvDx68EAADW6yDDnynEAAUAB6zEAGDZqyGDVqzEAAB6yDAryDxyjDADeynEABypGAACCRABysDAAxDxysDADhymGDfi8EAADfi8EADTiyG6Bz4m2lWBjkn7oJ") (nTree "9-f____Ob9_NaBALAXYAjDi6xFADIq8EDYqyGDnqzEAArD2qzEAADI60FAADL6kHAB6tEAD2q8EADe60FDg6nEAAATAkDi6tEADJy4DBqmGADJy4DADQ6yDABzpm-qwBABy4DAYAfD2q8EAAcDf6yDAGADL6sDAAHrB74m2lnBBjx10jgBAB74m2hTAEAB6kHArB74-4oPB74-4oPAADL6uCAB6hHAB6yDAAWDi6sDDxy4DAABqmGAAQAWAYDzqjDAAAHNAcADi6jDABjjj5vYABrtknvYABjjj5vYAVglmB9wGBlvGAB7kn55UAlB70t45UB7kn5hUAglB74z05UB74m2hUlB78syhUB7kn5xCADWi2BADe60FABjhn2rwBAPABy0FABZ") (by decide +kernel)
theorem r256 : batch 256 257 := oneBatch 256 (nTree "9-ff___Ob9_NaBAIAVbAlDiy5BAAoDt68EAAB6zEAAiDiy4DAAB68EAvDx68EAADW6yDDnynEAAUADhy2BB6zEAGDZqyGDVqzEAAB6yDAryDxyjDADeynEABypGAACCRAD2q0FDeynEDhqyGAAAbAiDiy4DADJiyGBypGlD3ypGAADJiyGAADTiyGDfi8EA6B97HBjkn7sJ") (nTree "9-ff___Ob9_NaBALAXYAjDi6xFADIq8EDYqyGDnqzEAAAD2q8EADe60FAAATAkDi6tEADJy4DBqnEADJy4DADQ6yDABzpm-qwBABy4DAUADf6yDAD2q8EAEAPDty0FAAHrBjx10_fBjx10jgBABjx107fAGABy4DArB74-4sPB74-4sPAAYDyq8EAADCqnEAAAQAWAYDzqjDAAAHNADi6jDABjjj5vYABj8k2rXAVglmBjjj5rYBjjj5rYABj4jtvNAlBjjj5rYBj4jtvNAglBjjj5rYBj4jtvNlBjjj5rYBj4jtvNADWi2BADe60FABjhn2rwBAYAABy0FABZ") (by decide +kernel)
theorem r257 : batch 257 258 := oneBatch 257 (nTree "9-b__7__3f_NjJAGARAgiDiq8EADHyhHDyypGABykHAMDqykHADHyhHDDiyGAB6hHADuyhHAByxFAAeADhqtBADIy4DDLqsDDoqnBDUynEDuyrCABjpuuuKADL60FBykHAAeDiqtBADL60FDy64DDr6jDDDi5BAAADq60FAB6kHASAtADuyhHADIykHABizEAAB6kHAADq60FADi6kHDM6xFB6jD") (nTree "9-b__7__3f_NjJAHQcAhjDi6jDAADsqxFABqyGAAagD2qxFAADkypGDlikHDwi0FAADBqzEDoqnEBikHAAaADg6nEABysDAAPDvynEABRADHypGDrqkHBihHAAMfDi6nEAABynEADQ6yDDhikHDwi0FAAPqwxDxy4DAADdqkHDcq0FAAAtD2qyGAADhihHDgixFAADvypGAByjDAAlDyihHADbquCADHypGAv0Bz5x0xIBztknjH0Bz8k2jHBzzk-qDADRytEDHypGA") (by decide +kernel)
theorem r258 : batch 258 259 := oneBatch 258 (nTree "9-b__7___f9NYQAHKAdAguD2i5BAADK64GADS6kHBqyDAAODe64GDW6yGABqeADS6kHADW6yDDa6jDBq2BAAQDui4DADL60FADIy4DDU6jDDoqnBDhymGABjpuuuKAqDtqyDAB6zEADeqzEADx6zEB6jDAAYAfDi6kHAADj6yDADr6zEDwynEABjpu4_kBAB6yGAdAkADui4DADmqyDADTykHDhymGDeynEAAARAiDiq8EAABiyGADdqsDAB1vBABymGAAlnxD3ymGAAXDUy0FDqykHAB64GABRAAY0D3ynEAAADb6kHB64GAADc64GDdy4DDrqnBAAAvDx6zEADa6jDDeynEAAADiqeBq2BAAVADUy0FDcq8EBy4DADjykHDFqnBA") (nTree "9-b__7___f9NYQAFALhjDi6yDAADsyjDDjqyGAAGDvypGDXqkHAABynEAAyDxyjDADkihHADUq8EBq0FAADmq0FDUqzEABytEAANADcq0FADL6mGDD6nEDkqkHDUq8EDwixFAAYDkqsDADW6mGBynEAPDg6mGAABzy-ymuBATApzD3ikHAADd6jDDsyyDAAADd6jDDg6mGABy4DAByrC") (by decide +kernel)
theorem r259 : batch 259 260 := oneBatch 259 (nTree "9-b__7___f_NUJAEAPfADe6kHADM6hHDCqtBAAnDt60FAB6xFADr6zEAADwynEDXyrCABjpu4_kBAejDi6hHAADDi5BBqyGAADhqyGADcq8EBynEAAMADey0FADHyxFDxykHDuypGAAByhH") (nTree "9-b__7___f_NUJAHQcAhjDi6jDAADsyyDADjqyGDlqhHAAAyDxyyDADlikHAB6nEAABqzEADg6nEACxZABysDAAMfDi6nEAABynEADQ6yDDhikHDwi0FAAPqwxDxy4DAADyixFADHqnEAAB6mGAAgD2q0FAADH6yDDhihHBixFADHyjDDhihHBixFAAkADyixFABypGABqkHAAeD2qzEAADQ6yDBypGAAyDxyjDADbqsDDdqkHDfitBDhihHAABytEAAjDyitBADxytEBquCADyihHADHypGAv0Bjui2jnBBjui2_S0Bjui2jnBBjui2_S") (by decide +kernel)
theorem r260 : batch 260 261 := oneBatch 260 (nTree "9-b__7_-_f_NCBANAgiDiq8EAnDyypGADHyhHDFq2BDYymGDwynEBqyGADDi5BDwynEByrCAJAlDiqtBAAADj60FDDi5BAB6zEAyDxyhHADhypGAADIykHDYymGBqyGAAeADhqtBADIy4DDLqsDDoqnBDUynEDuyrCABjpuuuKADj6xFDl6zEDwynEByrCAi4D3qzEAAAB64GADEy5BDkqyGA") (nTree "9-b__7_-_f_NCBALAMVAxDxysDAADyixFADnqzEDdqmGDoqnEAAcDd6yDADUq8EBq0FAByrCAAUADnyjDADkypGDLynEBymGADkqmGDoqnEAAnD2qyGAADQ6yDDM6jDDkypGDwixFABy4DAADQ6yDDM6jDABy4DAMAoAvD2qkHAACiBDhihHAHDM6jDDW6nEAADL6mGDUitBB8MAAafADg6mGABZABynEAB6jDAQADfisDABBADUqsDBtsB") (by decide +kernel)
theorem r261 : batch 261 262 := oneBatch 261 (nTree "9-f_3__b_V7MbLAEAZAgnDy64DAADDi5BByrCAD1qnBADPqtBDkqkHADRy5BBypGAYADr6sDAACBZADRytBBytEAByuCANAhDyqkHADgqyDAAqDyq0FADNqyGDgqyDAAA4D3qyGAAABrkn74rBAlDyqhHDOi4GABqyDADyqxFDtqyDBi4D") (nTree "9-f_3__b_V7MbLAEAWYAiDi6kHADty0FBynEADxy0FAAB6hHAAUDi6mGDxynEAABytEAUDi6mGDxynEAADkquCDDqtEAABrym29qBANAhiDi6sDAADnyyDDPymGByuCAAqDxy4DAADDqtEAAAXDxykHAADD6jDAAAB6jDAqxDxy4DAADDqtEAAAB60FADxykHADe60FADDqtEAAB6nE") (by decide +kernel)
theorem r262 : batch 262 263 := oneBatch 262 (nTree "9-bf3__f_3_MDAAPWAYfAiDi6kHAASDZi4GADr6sDDwytEADj60FBj5py_kBADq60FAdD1i4DADk6sDBj2xx_kBAB6sDAAlDiqtBAAAnDq60FAAB68EAA0Dxi2BDeynEDoi8EABy5BADj60FDZi4GAAAuxDx60FAADhy2BDoi8EABy4DAAAgDiq8ED264DAABqsDAAdDhi4GD1i4DAABy2BASDhi4GDwi8EAAD2itBBqyDAOAVgDi64GADr68EBqyGADx68EDhqyGADIy4DDoqzEDnyrCAADUy0FDhy2BADcq8EDnynBDoqzEAAvD26sDAABqtBADPqtBB64D") (nTree "9-bf3__f_3_MDAAQAYoDyitBADcqyDDrqjDDLi2BAADeinBAD2qjDBi2BAAPDti2BADRytEDqynEAADi6nEDhikHAAPAAGAqwxDxy4DAABq0FAAFAUeiABrtpu2jBABrtpu2jBABrtpuuRABrtpu2jBAeBz-ouqfBz-ouqfAAMAUeiAnABrtpuuvBABZABrtpuuvBABz-wtuvBABrtpuuvBAUBz7wtyvBBtmBAFAMADsq8EAUBrtxtqfBrtxtqfABRAB1mBAAqFAMDsysDAABr5puyYABJAAeBrnpuyvBB9mB") (by decide +kernel)
theorem r263 : batch 263 264 := oneBatch 263 (nTree "9-bf3__e_3_MDAAPWAYfAiDi6kHAASDZi4GADwytBDr6sDADj60FBj5py_kBADq60FAAAD1q2BADk6sDBj2xx_kBAAlDiqtBAAAnDq60FAAB68EAA0DxytBDeynEDoi8EABy5BADj60FDZi4GAAAuxDx60FAADhy2BDoi8EABy4DAAAgDiq8ED264DAABqsDAAdDhi4GD1i4DAABy2BASDhi4GDwi8EAAD2q2BBi4DAOAVgDi64GADr68EBqyGADx68EDhqyGADIy4DDoqzEDnyrCAADUy0FDhy2BADcq8EDnynBDoqzEAAvD26sDAABqtBADPqtBB64D") (nTree "9-bf3__e_3_MDAAPUpAuDxynEADji2BADaqjDBitBADti2BADJqhHDUitBDPi0FAD1isDBjnpyrSAAGAqAxDxy4DAABq0FAAiAnABlmBABZABtlBAFAMABq8EABRAB9lBAAMAVDxysDAADUqjDDJqhHDji2BDPikHAADCy4DADrqjDDMitBDji2BBinBAYepADyitBADrqjDADIymGDYisDADwi0FBjnpuqSAAFABysDABJAAANABitBABysDAAMAADhikHAB6jDAAAB1lB") (by decide +kernel)
theorem r264 : batch 264 265 := oneBatch 264 (nTree "9-ff_9_-_9_NCBANXgiDiq8EAAAoDrqkHADA64DDmq0FDhqyGAADwytBBq0FAAloDtqyGADRytBBypGAHDui4GABytBADRy4DBqsDADLqsDADRy4DDDijDDyqkHAABl3GAVABy4DADA64DDkqkHBq0FAMAViDiy4DAADwytBD1q2BAADhy2BADW6yGDni2BD2q2BAPoxBz4m2vKBz4m23KABz4m2vKABz4m2vKAIAB64GABypG") (nTree "9-ff_9_-_9_NCBAMAXYAiDi60FAADqykHADmysDDHyhHAAADH6yDAAHpABynEABZABynEAUADf6yDDtysDADnyjDDoyrCD2q8EAABq8EALAnAyDxyhHADa6xFAAAAeDi6xFD2qzEAABy0FADP6tEDoqnEDLiyDAAPiAAzDlynED3ijDAADU6hHDjy0FAABBAAB6hH") (by decide +kernel)
theorem r265 : batch 265 266 := oneBatch 265 (nTree "9-bf_9_-___NCBANAgiDiq8EAAAHpvDuiyGADGi2BDkqyGAADhqyGAAADwytBD1q2BAAEADwytBD1q2BAABypGAAeADLqsDDhqtBADUy0FDRy4DDDijDADp6xFABr0lnlBADj60FDk68EDwytBAAIAUDiqeAADj64DDk6sDD1q2BDli4GDWi8EAADtqyGDui4GDfi8EA") (nTree "9-bf_9_-___NCBALAMAVxDxysDADf6yDAB6tEAADf6yDADnyjDDoyrCD2q8EDPihHAAAUDi6yDAABq8EAeADg6tEDyq0FAABy4DAMAHpuADvymGDzqhHAACiBDhihHADWi0FDLijDDMisDAAAloABihHABZADUitBDLi2BBi0FAPiAAzD3ijDAADUqjDAVB9sBB1sBAABihHADhihHADUitBAVguAyB7pmn1EB7pmn1EAB7pmn1EAyBr0l7mGBr0l7mGAgBz4jnnGBr0l7mGAPADeijDABBABqjD") (by decide +kernel)
theorem r266 : batch 266 267 := oneBatch 266 (nTree "9-bf_9_-_9_NCBANAgiDiq8EAAAEADwytBDq64DDW6yDD1q2BAAlADuypGBqyGADDiyGAAAeADLqsDDhqtBADRy4DDDijDALAYDy6sDAAB92GADU6sDAADk68EDwytBDuypGAAIAUDiqeAAB64DADuypGDtqyGDfi8EA") (nTree "9-bf_9_-_9_NCBALAMAVxDxysDADf6yDAB6tEAD2qyGADf6yDADnyjDDoyrCAAAUDi6yDAABq8EAeADg6tEADUqzEAABy4DAMAHpuADvymGAAEABqjDAB9rBACiBADLinBADfitBABsNAAjsADUitBDLijDBisDABZADLi2BgBlpIB9oIAPiAAzD3ijDAADUqjDAAAB1oIAADfitBAgvD2qjDAABkNABqjDAPADeijDABBABqjD") (by decide +kernel)
theorem r267 : batch 267 268 := oneBatch 267 (nTree "9-f____739_NBAAVZAgiDi64GAoDr68EAADyqhHDui4GAADu6zEDwytBDq64DDU6jDD1qnBAAlDiy5BAADmytBDq64DAB68EAeADhy5BD1qnBAADk68EDmysDDuypGAAvAAxDx68EAAADb6sDDl6jDABixFAAtDxytBAADUynEAAUApDr6zEAArDwynBAADhinBDV64DAADwynBADYinBDHyjDDJiyDDXypGAAZAD1qnBADj64DDkqkHBq0FAB6sD") (nTree "9-f____739_NBAAPWYAfiDi6kHADqy0FDWqyDDlinBAADqy0FADMyxFAB6mGAxDxy0FAAADM6hHB6xFAuAUADvynEACiRADC6sDDH6yDDD6jDAADCqnEAAAUABytEABZAUADkytEADqynEDHyrCDWi2BADe60FD1iyDABr4m-sKAGDVqnEAABqtEAQADRytEADU60FDjykHDHypGADD6jDBquCALDjyhHADd6yDAAYDb60FABykHABtS") (by decide +kernel)
theorem r268 : batch 268 269 := oneBatch 268 (nTree "9-ff___739_NBAAVZAgiDi64GAAoDr68EAADyqhHDui4GAADu6zEDwytBDq64DDU6jDD1qnBAAlDiy5BAADmytBDq64DAB68EAeADhy5BD1qnBAADk68EDuypGABytBAvAAxDx68EAAADb6sDDl6jDABixFAAtDxytBAADUynEAAUApDr6zEAArDwynBAADhinBDV64DAADwynBABinBAHD1itBADlihHDWixFDjypGDUytEAAD1qnBADj64DDkqkHBq0F") (nTree "9-ff___739_NBAAMAXYAiDi60FADqykHDWqyDDHqyGADLy4DByxFADqykHADHyhHADSy4DADkytEDWqyDD1iyDABr4m-0KALUDi6yDADMytEABypGAATDg6tEABZAB6jDAPDSy4DADD6nEBytEQADRytEDDqtEAgl0Bl4GB0vBABt3Gl0Br5p4rGBr5p4rGABr5p4rGABlSAUADf6yDAByxFAGDVqnEAABqtEAPWnAxDxy0FAAADM6hHB6xFAAUADvytEABRADCqnEAADkytEDlynEDCyrCAAQDvytEAAB6xF") (by decide +kernel)
theorem r269 : batch 269 270 := oneBatch 269 (nTree "9-f_39_v_9_PBAAVZAgiDi64GAADr68EDq64DAAAeDi6pGAAB68EAvDx68EAADfytEABy2BAAUDi6yGAADIysDDwytBByuCAUADc6yGAAHDYijDDPinEDliyGAD3ypGLqtwB7pmnvKBjk_m0JAB7pmn3KAB7pmnvKAB7pmnvKADHyyDDhqtBADyqxFDtyuCAAZAB64DABitB") (nTree "9-f_39_v_9_PBAAPAWnAuDxy0FADbqsDADM6hHBqyDAiDi6kHD3inBAADMyxFByhHAQAVDxytEAB6mGAB6mGAUDxynEAADJ6sDDHqmGDoijDAABRAUADb6mGDpytEADlynEDnqzED3itBAAD0quCADUqsDDjqyDAAMXYDb60FADM6hHBqyDAArAByjDABZADU6hHDnyjDAAQADU6hHADHyjDDJyyDAADHyhHD2qjDBinE") (by decide +kernel)
theorem r270 : batch 270 271 := oneBatch 270 (nTree "9-ff39___9_PBAAVZAgiDi64GAADq64DADk68EADwytBDJq0FD1q2BAAAeDi6pGAADk68EDuypGDmqyDAAvxDx68EAADb6sDDfytEAAA0DxytBAADb6sDAAAUDi6yGAADwytBAB8rBAUADc6yGDHyyDDL6mGDhy2BADDijDDyqkHABzk_moBAZAB64DABitB") (nTree "9-ff39___9_PBAAMAXYAiDi60FAADqy0FDuyhHDWqyDBqyGAAuALUAAwDxyjDADoqnEAPglB0qBBsjBlBsnBB7uyz6GglB0oBBsiBlBslBB7-4y-GAVDvytEAHglB00BBsxBlB8yBB7uyz6GglBk0BBkxBlBsyBB7hntxCATDvypGAHglBszBB8wBlB8xBB7ryn-CglB7-4ykEB7mm78ClB7nsr8CB7hnt9BABynEADsysDDvytEAABswBAVDxysDAHDoqtEAPglBspBB8iBlBkmBB7uyz-GglB7kn55JB7kn5tIlB70t4tIB7kn5xHADLijDglB755kxFBj4rsnGlBr5p4nGBj4rsnGADLy4DDDyyDAglv04AB7uyz0EAB7uyz0EAB7uyz0EA0B7uyz0EBzuyn6GAvBj4rsnGBj4rsnGAl0Br5p4nGBr5p4nGABj4rsnGAAqABysDABZAVAqDtysDADMyxFDnyjDD2qyGABynEADuyjDADU6hHDLy0FBytEAnDzqyDAAABqtEAPWnAAxDxy0FD3i2BAAAB6hHAAUDxynEAADoqnEBkkBABRADuyjDDlynEDpqyDBqzEAQAB6hHAByjD") (by decide +kernel)
theorem r271 : batch 271 272 := oneBatch 271 (nTree "9-ff39_v_9_PBAAVZAgiDi64GAADr68EDq64DAAAeDi6pGAAB68EAvDx68EAADfytEABy2BAAUDi6yGAADwytBAB0rBAUADc6yGDHyyDDhy2BADDijDDyqxFADLqyDAAZAB64DABitB") (nTree "9-ff39_v_9_PBAAMAXYAiDi60FAADqy0FDuyhHDMytEDWqyDBqyGAALUAArAwDxyjDADoqnEAglBsqBBkjBlBknBB7uyz6GADRytEDPypGDLynEAAAsABytEABZABytEAAVDxytEADoijDAglBkpBB0iBlB8lBB7uyz-GABy4DAUArDuyjDADU6hHDLy0FAAQADU6hHABytEABy0FAnDzqyDAAABqtEAPAWnDxy0FADcqyDDMitBDgi2BDeinEAAA1DQynEABRAAADoqnEB8jBADuyjDDpytEDlynEBqzEAQAB6hHAByjD") (by decide +kernel)
theorem r272 : batch 272 273 := oneBatch 272 (nTree "9-b__9_u_f_PCBANAgiDiq8EAAMnDqykHADA68EDmysDDHyhHDDiyGAABysDADwytBBq2BAAeADhqtBAHDIinEDoitBADM6pGDx68EAYn2Brkn5vKBrkn53KABrkn5vKABrkn5vKADUy0FDRy4DADtykHDp6xFAADjykHB68EAIAUDiqeAADj64DD1q2BD0qyGAAD3qyGAADIy4DA") (nTree "9-b__9_u_f_PCBANAPAhiDi6sDAADrqkHADmy4DDHypGAADxy4DADyihHADg6tEBqzEADH6tEAAHrABqhHABZABinEALAoA4D2qmGADQ6uCAAAAUDi6uCDxyrCAABqsDADY6yDDnyjDDUitEAAYiD3inEAADW6mGDlynEBqsDABBAAB6mG") (by decide +kernel)
theorem r273 : batch 273 274 := oneBatch 273 (nTree "9-b_39_v_f_PCAAOAVgiDi64GAADr68EADj60FADIysDDwytBBq2BAAeDi6pGAADjykHB68EAUADUy0FDc6yGADHqtEDDinEDhqtBDtykHABrk_hpBADj64DDmytED0qyGAAgu2D264DAAADS60FDgqyDAAA5D2q2BAAADS6hHB6pGAAD3i4DADa6pGDdirCDpq2BAAAeDi6hHAADDi4DA") (nTree "9-b_39_v_f_PCAANAPAhiDi6sDAADMytEBypGAqDxy4DADyihHADBqzEDWquCDoqnEAADxypGD3ihHAALHrA0D3i0FAACiJDcq0FDdqhHDaqnEAAAqABq8EABZAeAAwD2qnEADuyjDAABqyGAABq0FAgD2q0FAADDyyDDUinEVlB7254wFBj018qGlBz5h2nGBj018qGADUq8EDDqtEAVluyAB7tsj1EAB7tsj1EAB7tsj1EAuBj018qGBj018qGAlBz5h2nGBj018qGAYfoAA2D2qsDD3itBAAAB6mGAALAeD2qnEADByjDAABJABinEADLyrCDBqzED0qnEAAALArDuyjDADpytEDLynEAABqnEADL6mGDMytED0quCA") (by decide +kernel)
theorem r274 : batch 274 275 := oneBatch 274 (nTree "9-b_39_u_f_PCAAOAVgiDi64GAADr68EDIysDDwytBD1q2BAAAeDi6pGAADjykHB68EAUADUy0FDc6yGADDinEDhqtBDtykHADHyhHAADj64DD1q2BD0qyGAAg5D2q2BAAADS60FAB6pGAAAeDi6hHAAB64DAAeDi6hHAADDi4DA") (nTree "9-b_39_u_f_PCAANAPAhiDi6sDAABy4DADxy4DADyihHADBqzEDoqnEAB6mGALAgD2q0FAADByjDDDi0FAAeD2qnEAADDi0FAAArADDqhHBinEABZAYfoAA2D2qsDD3itBAAAB6mGAALAFD2q8EAByjDABJABinEADLyrCDBqzED0qmGAAALArDuyjDADLynED2qyGAADkqmGBqnEADL6mGA") (by decide +kernel)
theorem r275 : batch 275 276 := oneBatch 275 (nTree "ZF_96_3v_-_OOAAZAgDi64GAAoADr68EAAFADNykHDmysDDDiuCAADPi2BAaBj5psjmBBjk305oBAAqDpq5BAABqbAoADx68EAABqtBAA0DxqbAAABqtBAvDx68EAAbDaqtBDyqhHAABqeAAlDiqeAADHqpGDmq5BDDi2BA") (nTree "ZF_96_3v_-_OOAAYAjDi6hHAApDrqjDD0ibAABqxFAoAAv2D2qsDAAAAGDN68EAAABz4rytYAAFADmq8EAAHZAB68EABrn0t2xBZAB68EABrtp4pwBAGADVq0FABr0l55uBAB9zBACiJC2ZAANAAHbBrt8pyxBBrn8p2xBbBr5p4hwBBr5p4pwBAABtyBAXADuyhHAAGANDry4GAB68EABRAvBrmu4jvBBz4rypYAAbADkqkHAAAB7jrsjfABie") (by decide +kernel)
theorem r276 : batch 276 277 := oneBatch 276 (nTree "ZF_96_3v_u_OOAAZAgDi64GAAoADr68EAAFADNykHDDiuCAADPi2BAaBj5psrmBBjk309oBAAsDrqbAABi2BAoADx68EAABinBAA0DxqbAAABinBAvDx68EAAdDcqeAABinBAAlDiqeAADHqpGDDi2BA") (nTree "ZF_96_3v_u_OOAAYAjDi6hHAApDrqjDD0ibAABqxFApAAFAqADsq8EAAHB9yBBr5p4lwBAAB68EAGANADVq0FADry4GABr0l59uBAABrp-mihBAABlUAAAqABq8EABZAXADuyhHAAGANDry4GAB68EABRAvBrmu4nvBBl0BAAbADkqkHAAAB1yBADDqhHBie") (by decide +kernel)
theorem r277 : batch 277 278 := oneBatch 277 (nTree "ZF_9a_3v_-_PJBAOAAZADi64GAAGAqDtysDDpq5BAADuyjDDrqbABykHADr68EBysDAjDi6yGAADr68EDmysDByjDAAb2D2y4GAARDtykHAArBjyu45uBBjkvs5eAAAXDxykHAAHDlipGAABr0tjrvBAAXDxykHAAHAD0ipGDzikHAAB0hC") (nTree "ZF_9a_3v_-_PJBAGAXAZADi68EAAAHqDyq8EADry4GDuyhHDnqzEDoizEAADzqzED0izEAADzqzED0izEAADry4GAASDuyhHADD6zEYDa6xFAABz5x0xaADmq8EBqzEAboAnDyipGAAHDlqhHAABj88kzxBEABqjDAB9gHACiBDDi4GAZDeibAABjhn-mkBACiJC2ZAADDqhHAYDaqjDAABrkntnkBAHpvADzqhHABi4GABi4GAAYABqsDABlhHEAYAoADji5BD0ibAABqjDAB7ri5PAB0hCASAaDi6zEAD0i8EADuyyGBqsDADi6xFADyq8EDrqjDDnqzEDuibAAYAEAnDyi5BADlqjDBr4r4pwBABibABJABi5B") (by decide +kernel)
theorem r278 : batch 278 279 := oneBatch 278 (nTree "ZF_9a_3v_u_PCBAXAnADtykHADnyjDAB6xFAADoqbAB68EAOAByyDAAbDyy4GAADDipGA") (nTree "ZF_9a_3v_u_PCBANAXAZADi68EAAAHqDyq8EAABqzEADzqzED0izEAADry4GAASDuyhHADD6zEYDa6xFAABj4j72OABq8EAbAoADjipGACiBDDi4GAZDeibAABjhn-ykBACiJDDqhHAYDaqjDAABrkntzkBAApABqhHABZASAYD3itEAB6xFADuyhHBixFAZABqzEABR") (by decide +kernel)
theorem r279 : batch 279 280 := oneBatch 279 (nTree "ZF_9a_3v_2_PDAAZAgDi64GAAoADr68EADIiuCDPikHADu6xFB1iIAAnDp6xFAADHyjDBqbAA0DxqbAAAB6hHAvDx68EAADbinBAByyDAAlDiqeAADjykHDmysDDHyjDBiuC") (nTree "ZF_9a_3v_2_PDAAYAoAv2D2qsDAASDf6zEDuyyGAADCy4GDVi5BAAApABqjDACiRCxZAGDN68EAAB6xFAArwD2qxFAAAZDeibAABi4GADyq8EADi6xFByhHAApAD2qjDADuibAAAXDi68EABq0FABZASAXADuyhHADoi8EADNy4GAABqhHAZABi5BABR") (by decide +kernel)
theorem r280 : batch 280 281 := oneBatch 280 (nTree "ZF_9a_3v_m_PDAAZAgDi64GAAoADr68EADIiuCDPikHADu6xFBl2EAAnDp6xFAADHyjDBqbAA0DxqbAAAB6hHAvDx68EAADbinBAByyDAAlDiqeAADjykHDHyjDBiuC") (nTree "ZF_9a_3v_m_PDAAYApAvD2qjDAASDf6zEDuyyGAADVibAAArwD2qxFAAAZDeibAABi4GABq8EAAFAXDi6xFADmq8EAAAqABqkHABZAGAZADJq0FBixFAABtwFACiRBtgBASAXADuyhHADoi8EADNy4GAABqhHAZAAGDsq0FAAB9vFABR") (by decide +kernel)
theorem r281 : batch 281 282 := oneBatch 281 (nTree "ZF_97_3v__3OyAAFAbhiDiy4DAAnDqy4GAABysDAAlDiqtBD3qhHAADpqpGABysDAqxDxysDAADUy8EAAAeDiqtEAABq5BAADxykHD3qhHAAAXDiy0FADsy8EDwqxFAADDirCDtysDDpq5BD2y8ED3qxFAAGAlDiqtBADwq5BADkqhHAADxq5BAADVqxFDWi0FACDZAmagAjAp1Bt2IB1uH1B90IB1tHAB14BAAB9qDA1Bl2IBtuHAapB11IB10IABt1I") (nTree "ZF_97_3v__3OyAAZAgDi64GADlyzEDji5BAAADji5BACiBDa6hHBitBAAjDi6hHD3itBAABy8E") (by decide +kernel)
theorem r282 : batch 282 283 := oneBatch 282 (nTree "ZF_97_3v_v3OfcAHMAdhpDqipGAAaDoitEABy8EADiirCAGADvikHAANSBjuyxjKBjuyx3ISBj-oy3IBj8s4lHABiuCAAbDyy4GAADxiuCDbitEANSBjryxjKBjryx3ISBj7oy3IBj8sslHADUy8EAAAfDsitEADiy0FBqxFABy4GATAloDvqhHAADgqxFAADVqxFDWi0FAACABAamp1Bt3EBl1E1B12EBj8kt1GApB92EBt2EAm1Bl3EB90EABj8k51GFAbAhnDqy4GAADby8EAADUy8EAAYAXDiy0FAAAnABykHABt1EEAnABsWAB8VAB0UAXDxykHBt0EABkWCAJCCZAoDvqhHAADgqxFA") (nTree "ZF_97_3v_v3OfcAEAaDi6yGADlyzEABy8EADi64GDxyzEDaqjDBibAHAXDi6zEDxyyGAADYqhHDnqxFDZi4GDoi8EAAAXDi68EDxy4GAAbDyqkHAAB0U") (by decide +kernel)
theorem r283 : batch 283 284 := oneBatch 283 (nTree "ZH_9v_3__-_OfCATbAozDyqhHADZqyGADlikHAADi6kHDx60FAADZqyGADi64GB68EAAgDi64GAAqDpq5BAABqrCAeDiqtBAAB60FAAotDvqpGADJq4DDFq5BAADRysDAADRysDDSq5BAASApD0i4GAAADi64GDt68EDHqrCDIiuCBieADRieDtqyGAABquC") (nTree "ZH_9v_3__-_OfCAEAYADi6hHAAFDninEADtykHDpyhHDyq4GDrqjDAADWqyDADryyGDyq4DATBjhvs9zBBjhvsp0BAgDi6yGD2qyDAABi5BAFAXDi6xFDxyhHAADyq4GDYqyGABjz8k7rBATADwi0FABBAB68E") (by decide +kernel)
theorem r284 : batch 284 285 := oneBatch 284 (nTree "ZH_9v_3__--OZBAGhotD2qmGAATDvqpGAADe6kHB60FADtqyGDli4GAB6kHAAiDi6kHAB68EAvDx68EAAAAaBrnsypvBBjnknzgBAAHuD2ipGADe64GB60FAADi6kHADOi4GABikHAgiDi64GAAqDtysDDpq5BAABr09p2xBAB60FAADe6kHAB60FAAoxD3qyGAATDpqpGADSqtBAADmysDAB6kHADPqpGADli4GAYAB6kHABjt8h7lBAAgDi64GAAB60FAOAgDi64GADtysDAADlimGDni2BAAhDiy4DAADt60FDni2BABimGAXDximGAABipG") (nTree "ZH_9v_3__--OZBARAXAYADi60FADnqzEADtykHDpyhHDyq4GDWi8EAADtykHADOyhHDgi5BAB6yGAnADyq4GADYqyGAEAB6hHABjz8k_rBACiBAB6hHAnA3D2qyGAAB6xFACxJDsq8EAAAjDi6hHAABqsD") (by decide +kernel)
theorem r285 : batch 285 286 := oneBatch 285 (nTree "ZH_9v_3__6_OCAAYAiDi6kHAnADt60FADPq5BADHqrCDIiuCDrieDli4GAAAqDtysDAABqrCAAwDxysDAADgquCAAxDx60FAAbDey4DAABquCAAhDiy4DAADoqrCDPq5BA") (nTree "ZH_9v_3__6_OCAAYAjDi6hHAApDrqjDABitBADpqyDDJqxFDti2BDBinEDPi0FAAoADrqsDABq4DACxZAFDI60FAATBtXB1WAaAgDi6yGD2qyDAABi5BARABq4DABR") (by decide +kernel)
theorem r286 : batch 286 287 := oneBatch 286 (nTree "ZH_9u_3__-_OOAAYAiDi6kHAAnADt60FAFAGDPqpGDoqrCD0qmGAADlimGBiuCADPq5BADrieAZa5BrkvjzyBBj5psrmB5Bjk305oBBjk309oBA5Brh305IBj5psrmBAAoDt68EAABqrCAnDq60FAAB68EAxDx60FAAB64GAAgDi64GAAGDPqpGDoqrCAAB7kn5xb") (nTree "ZH_9u_3__-_OOAAYAjDi6hHAApDrqjDADyitBADWi2BADBimGATBjhvs9zBBjhvsp0BABqxFAov2D2qsDAAAADC68EADI60FAAAFADNykHDmq8EAAGADV68ETB10BBt0BABtzBAFARADT60FABZABq8EAAAB68EAXADuyhHADNykHABRAGDkqkHADgi5BBipGAyD3ipGAAABlzB") (by decide +kernel)
theorem r287 : batch 287 288 := oneBatch 287 (nTree "ZH_9u_3__6_OCAAYAiDi6kHAAnADt60FADPq5BDHqmGADrieAa5B1mIBlhF5BlmIB1gFAAqDtysDAABqrCAAwDxysDAADgquCAAxDx60FAADgquCABy4DAAhDiy4DAADlimGBqrC") (nTree "ZH_9u_3__6_OCAAYAjDi6hHAApDrqjDABitBABqxFAoADrqsDADmq0FADIykHAACxZAFDI60FAATBlXBtWARAXADtykHADOyhHDgi5BADJ68EAABqkHASADuyhHABRABqhH") (by decide +kernel)
theorem r288 : batch 288 289 := oneBatch 288 (nTree "ZH79_33_f7_OVBAbhnAD2y4GAAEADey4DADTykHDmysDABquCARDey0FDtykHAAHDWinEDlimGAABkQAAiDiy4DABysDAwDxysDD2y8EAAAHDWinEDZirCAABquCAAYADmy8EADey0FDxykHBqnEAARDtykHAHDlimGDoiuCAABqrCABysDAXDiy0FADsy8EDpqmGDtqyGAAD2y8ED3qzEA") (nTree "ZH79_33_f7_OVBAEAgADe64GADW6yGDji5BDvitBAAGSBjhn2_JBjhn2jKSBj5p4zIBj5p4_IADty8EADlyzEADUitBAGSBjh30_JBjh30jKSBj5pyzIBj5py_IAch3D2qyGAAARDe68EDty4GAAHDW6zEDlyyGAABkQAANAB68EABJADmq0FAB68EAwD2qzEAAB6zEADc6zEByyG") (by decide +kernel)
theorem r289 : batch 289 290 := oneBatch 289 (nTree "ZH79_33_e7_OVBAbhnAD2y4GAAEADey4DADTykHBysDAHDWinEDlimGAARDtykHAABsOAAiDiy4DABysDwDxysDAAAHDWinEDZirCAABquCAAGeADoqnEADWinEDqimGADOibDKysDBqyGAADoqrCADNykHBysDAADxysDADOi4GADWinEAiB1pHBkiCAsD3qzEADsqnEABykHAD3qyGADWinEDqimGDpqmGA") (nTree "ZH79_33_e7_OVBAEAgADe64GADW6yGDji5BDvitBAAGSBjt0xjKBjx10nKSBjtpy3IBjtpyjJApDuyzEAADCy4GBqsDAGRDty4GAADUitBABjx94qBAYABqsDABimGAch3D2qyGAAARDe68EDty4GAAHDW6zEDlyyGAABsOAANAB68EABJADmq0FABqzEAwD2qzEAAB6zEADc6zEDNy4GByyG") (by decide +kernel)
theorem r290 : batch 290 291 := oneBatch 290 (nTree "ZH_9-_3_-V5OiUAFAbDdy4GAOAoxDx68EAAGAZD0qnEAASBjyz8wbBj4z80OAiBl6GB95GAAzDxqrCAADVqnEDWitEAADxysDBqnEAGABqnECDRAAswD0qnEAAPDQquCAABrhv45kBAA4DkqmGD3qzEADQquCDDipGAAAJDQqbAABrhv49kBAAoD0qmGAAAB64GAAZgDe64GAAHDOibAAoDrqkHABrtk59KADxqbBrzs4rzBAoDt68EAABZABqbANDdqsDAAB68E") (nTree "ZH_9-_3_-V5OiUAEADe6kHDf6hHAARDe60FDtykHAAB6xF") (by decide +kernel)
theorem r291 : batch 291 292 := oneBatch 291 (nTree "dH__-____8_NBAAZgAiDi64GAovDt68EADl6zEDOytBADHyjDDCq5BBynBASDmytBADuyjDBynBADHyjDBynBADu6zEDNqbADIysDBytBAajDi6yGAAAoDr68EAADIysDDHyjDBytBADHyyDBijDAoxDx68EAABy5BADl6zEDOytBAByjDAyDx6zEAABy5BABytBAvxDx68EAADf6yGABy4DAApyDx6zEAAABy5BADOytBDPq5BBynBAAjDi6yGAADIy4GDPqhHADuyjDDmytBBynBADIy4DBqsD") (nTree "dH__-____8_NBAAYAfiDi6kHADkitBDlinBAAjDi6hHAAAGMDqykHDmq8EABy4GADpyhHBqzEADpyhHByyGAeDi6hHAADui5BDkitBDti2BDlinBAAZAkDi6pGAAoDpquCDtieAABqrCACxZAGDN68EADD6zEABlTADO6zEAB1SAaAB6mGABR") (by decide +kernel)
theorem r292 : batch 292 293 := oneBatch 292 (nTree "dH__e____8_NBAAZgAiDi64GAAovDt68EADl6zEDXypGAByjDARDnynBADtysDDXy4GDPikHAaB9jIB1jIADIysDBq5BADu6zEDNqbADIysDBq5BAajDi6yGAADmysDDHyjDDqynBAADHyyDBijDAoxDx68EAABy5BADl6zEADHyjDBq5BAyDx6zEAABy5BABq5BAvxDx68EAADf6yGABy4DAApyDx6zEAAABy5BADPq5BBynBAAjDi6yGAADIy4GDuypGDPqhHABynBABy4D") (nTree "dH__e____8_NBAAYAfiDi6kHADlinBABqsDAkDi6pGAAADqykHDmq8EDHqzEAAAkADti2BADVi5BDlinBADH6xFDJ6zEBi8EAALDT6xFABqjDAB68EAZAkDi6pGAAoDpquCAADDyyGBqrCACxZADD6zEADN68EAB9SAaAB6mGABR") (by decide +kernel)
theorem r293 : batch 293 294 := oneBatch 293 (nTree "tc-3v_f_-9vNgdAHAcpADzihHAAEAAUDi6yGDx6zEAAmDRy5BDSqtBAAAdsBtmGBtlGABlmGACCBAmds1B94GBlrG1B90GB1lGA1B13GB1qGAdsBt2GB1zGABt1GAAnDz6yDAADOytBAAAaABixFADEy5BAAAGAbAoDyqhHAAJADi6yGDx6zEAABJAAeDiqtBAYDz6jDAAB6zEADxq5BB6yDAAYDyytEAAB6yGCARCBZAjDi6yGADu6zEDpytBADU6jDAADay5BDx6zEDp6yDBypG") (nTree "tc-3v_f_-9vNgdAGAdqDtiyDAADQyrCDeijDAABijDAAHADi6rCDxyuCAAAeDi6pGADuyjDDpytEADUqzEAADf6yDDxytEBqyG") (by decide +kernel)
theorem r294 : batch 294 295 := oneBatch 294 (nTree "98-_n___e7vPCAAUAaAfDi6mGAApDq6nEADK6zEABq5BAASDwieAByhHAB60FAOAgDi6yGAADl6nEAB60FAD3i0FADS60FDl6nEAADq6nEADByhHB6zEAAWDxq5BAAHdDni5BADV64DBipGADj64DB6rCADV6rCDjypGDUytEA") (nTree "98-_n___e7vPCAANWAqADsy4DADkypGACiRADM6hHAAAhDi6sDAByrCADMyxFBypGAVAAZDa6pGADmq0FDZqmGABqyGAAMDd6rCABZABqyGAADnirCADVq0FAALAByrCAQDkytEAB6hHABihH") (by decide +kernel)
theorem r295 : batch 295 296 := oneBatch 295 (nTree "98-_v___-9vNgdAHNcpvDzihHAKDoitBADci5BADRy5BBqtBACCBA1dmsBl5GBl1GsB12GB9zGAmB93GB11GAdsBtrGB9lGAB9qGAAdDni5BADRytBDV64DDW6yDDhi4GAADyqhHDzikHADiqtBDwq5BAADbitBADV64DDp6yDBixFAApDui4GAADcixFBytEADU6sDDcixFBypGAAKArDqi5BADK6zEDW6yDDYitBAADbitBAB6yGAbADyqhHADOi4GABlzGADOytEBqxFGAbAoDyqhHAAJAWDiqtBDxq5BAAVDi64GDx68EAAAB1mGABJAAWeDiqtBAAYDz6jDAAB6zEADxq5BDq64DB6yDAYADq64DB6yDADQ6zEAAAYDyytEAAB6yGCARCBZAVDi64GDx68EAAB6yG") (nTree "98-_v___-9vNgdAGAdqDtiyDAADQyrCDeijDAABijDAHArDui4DADIyuCDYisDAADfisDAB64DAAVDi64DDxysDAAB6yD") (by decide +kernel)
theorem r296 : batch 296 297 := oneBatch 296 (nTree "98-_n__9e_9PHAAOAaAgDi6yGAAoDt68EADl6zEAByjDADq60FDu6zEDsqrCDDieAApDu6zEADL60FDk68EAAVDt68EDwieAByjDADYyyDDL6mGByjDAvDx6zEAADe64GBibAAWADq60FAADi6mGD3qyDAADb6mGADZquCDV64DA") (nTree "98-_n__9e_9PHAAQAWAYeDi6hHADkytEADuyxFDzqyDD1ijDAAAnAHNDuyyDADoyuCAAchDi64DAABl9DAB64DADR6rCAAc5D3irCAAABz4u4rJABirCAVhDi64DAADuirCABijDA5D3irCAAADL6sDAABirCAAtDuyxFADkytEDcqyDDdqyGAAAHDJ6jDDR6rCDui4DDoisDAAVyB9_DB19DABt_DAAZDa6pGAC3ZAAFAdBt4DBt3DAB93DAHMDd6rCABquCAAAB12DftD2quCAAAADjqyDDBqzEBqmGAYAeADrqjDAADd64DBq8EAoAFADI64DDnirCAAABl3DADJ6sDDoijDAADJ6sDBijDAAbAB64DABR") (by decide +kernel)
theorem r297 : batch 297 298 := oneBatch 297 (nTree "98-_n__9e_8PHAAOAaAgDi6yGAAoDt68EADl6zEAByjDADq60FDu6zEDDi8EDYyuCDZqyDAApDu6zEADL60FDk68EDDi8EAAVDt68EAByjDADYyyDDL6mGByjDAvDx6zEAADe64GDZi4GAAAWADq60FAADi6mGD3qyDAADb6mGADV64DABipG") (nTree "98-_n__9e_8PHAAQAWAYeDi6hHADkytEADuyxFDzqyDBijDAAnAHNDuyyDADoyuCAADR6rCDui4DBijDAVhDi64DAAABijDAGAB6sDABz4m55FAADDi4DBijDAAtDuyxFADkytEDcqyDDdqyGAADDisDAVyB1_DBt9DABl_DAAZDa6pGAC3ZAAFABl4DAB13DAHMDd6rCAAnDzqyDABi4DABq8EAAABt2DhtD2qmGAAAAADmq8EDzqzEAAYAeADrqjDAADd64DBq8EAGADJ6sDBijDADI64DAB92DAAbAB64DABR") (by decide +kernel)
theorem r298 : batch 298 299 := oneBatch 298 (nTree "98-_m__9e_9PSDAMATAXDlimGADt60FBqrCADGibABysDASADiizEDRysDDuyjDAACABAB64DAAKAoDt68EAB6zEADQ6zEBieABizE") (nTree "98-_m__9e_9PSDANAQAcDi6jDAAsD1isDADuyyDDIyuCAABypGADuyyDADi6rCDoyuCADHypGBqkHAAbAB6sDADkypGBqjDAALAoDpypGAC3RADMyuCDXijDAAADRyuCADU6hHByxFAD3ijDAADU6hHB6pG") (by decide +kernel)
theorem r299 : batch 299 300 := oneBatch 299 (nTree "98-_n__9e7_PSMAEAOAUAgDi6yGAApDu6zEADL60FABysDADwieAByhHApDu6zEADL60FABysDAVDwieAByhHADUyxFDYyyDDL6mGDpyhHByjDABy5BAPADq60FDpq5BAACDZAgD264DApBliEB1hEADl6rCAB7pmntGASAXDiizEDuiyGAABysDABysDACCBABq4D") (nTree "98-_n__9e7_PSMAEAYeDi6hHAAoDpytEDyqsDAABqjDADRytED3itBADjyxFBqsDAAtDuyxFADkytEADD6rCBqyDAAVDi6pGADui5BAGDJqkHDPihHAAHDoyuCDJqhHAABk0CAD3i5BAGAHDJyyDApBz4u4rJBz4u4vJADd6sDABllCAHDJyyDAABz4m55FAchDi6jDADuyyDDzqhHAADuyyDDoyuCDzqxFAADuyyDDoyuCD2qxFAB6rC") (by decide +kernel)
theorem r300 : batch 300 301 := oneBatch 300 (nTree "98-_m__9e7_PCAAUAaAfDi6mGAApDq6nEADK6zEABq5BADsqrCABq5BAOAgDi6yGAADuyjDDl6nEBqrCAWDx60FAABquCADq6nEADByhHB6zEAAWDxq5BAAHD1i5BADlipGDjypGDUytEDVqxFBi8EADV6rCDjypGDUytED1yuCA") (nTree "98-_m__9e7_PCAANAWAbADi6sDAAFAoDpytEDyqkHAABqjDADpyxFABqsDAAoDpypGADbqsDADM6hHDlqjDBqzEADDqhHADuyxFAB18FAVAAZDa6pGABquCAADI6rCABZAAD1irCADDqxFDkquCAAQAVDpytEADU6hHB6pGADU6hHDpypGAD3i5BpBz4u4rJBz4u4vJALAYABqjDABRABqjD") (by decide +kernel)
theorem r301 : batch 301 302 := oneBatch 301 (nTree "9-_______9vNBAAVZgiDi64GAovDt68EADl6zEBytBAqDwytBAnDy64DAAGDZq2BALMPQB0tBBssBAB8sBPQBktBBjkv45GAB0sBAPQBstBBksBABrhv45GABi5BABynBADu6zEDwqbDXqnBAAlDiy5BAADq64DDp6yDAAoxDx68EAAGDhqyGADyqkHDoqnBALMPQBkiBB0fAB0gBPQBkhBBjkvs5GABkgBAPQB0hBBkfABrhvs5GADhy5BDYitBDfi8EAADl6zEBytBAiDwqzEADQ6zEDDiyGADXy5BB6jDABy5BAvxDx68EAADf6yGDhqeDmq2BAAA0DxytBAADiy5BDb6sDB6jDAAlDtqyGADiqeBytBADQ6yGDDizEDmytBB6yDAUAaDc6yGADl6zEADwynBDU6sDDYitBAADhy2BDr6zEADnynBDV64DDmytEAAZnDy64DAAGDZq2BDoqnBAABi5BAB6sD") (nTree "9-_______9vNBAAPWYAfiDi6kHADlinBADty0FDpyxFDHyjDDJyyDDIyuCDVi5BBitBAuDxy0FAADM6hHDH6xFDW6mGDIq4GAAQjDi6hHAADmysDByxFAB6mGAxDxy0FADgi2BAAQeDi6hHAAByxFABynEAuAUzDxynEAAaDb6mGAAB64DACiRALAGHVBlOBtIVBlMBtGAVB1MB9GAB9EAMDd64DDsysDAAAGHB9KBtJAB1JADC6sDDM6jDAglv0B84BB8vB0Bs2BBzuyz6GAvBs3BB01BAl0Bk4BB8uBAB7ryz6GAAUkDi6mGABysDABZADd64DDg6pGBysDAVAZDa6pGADI60FDW6mGDuyhHDkytEDYqyGDlinBAADb6mGDpytEAB64DAbnDyq4GAAGDZqmGDoqnEAABqpGABq8EAMXYAfDi60FADqykHDmysDDMitBAADxykHADMitBAAuAVhDi64DABysDAAAB9FADH6tEDD6nEAglv0B04BBsvB0Bk2BBzuyn6GAvBk3BBs1BAl0B83BB0uBAB7ryn6GABysDADX64DDmysDAALAjDi6yDADuyjDDoqnEADpytEDUqzEAADa6pGDxyjDDpqyGBi5BAB6pG") (by decide +kernel)
theorem r302 : batch 302 303 := oneBatch 302 (nTree "9-7_______vNdAAZgnuDy64DADW6yDADr6jDDCq2BDni5BADi6kHB60FADW6yDADS6xFDa6jDDoitBAAAViDi64GAAoADr68EDwytBAGDZq2BALMPQBjym7-JBjy74yIABjym7-JPQBj2x8yIBjkv4hHABj2x8yIAPQBjym7-JBjy74yIABjym7-JABi5BAB6zEAlDiy5BAAB68EAeDr6jDADey0FB6hHADL6kHBy0FAAPYDe6kHADM6hHDCqtBDk6sDAAAGDhqtBDoqnBAVxDx68EALMQBjzk7-JBjj74yIQBjnx8yIBjkvshHAQBjzk7-JBjj74yIADM6xFDHyhHB6zEADt60FDp6xFB6zEADhinBBitBAYDf6hHDy6sDADBy5BBqtBADhqtBDxq4GDoqnBALMBjzk7-JBjnx8yIABjzk7-JAYAfDr6sDADi6kHADmq2BAB60FAsDrqnBADM6hHDj6yDDmq2BAAB6jDADW6yGBy2B") (nTree "9-7_______vNdAAQVZekDi6pGAAoDpytEADCq0FDui5BDUitBADIysDBynEADqynEDHyrCDXijDAAAGDmq0FADDyyDBqkHADYqhHDnqxFAAFADI64DADf6yDADL6mGDxyjDDjqyGBqxFADJq0FADW6mGB6uCAtzDxytEAADb6mGDH6uCDmiyDAAAB6sDAADJqkHADb6mGB6uCAAbnDyq4GAALDYqyGDnqzEAADL6sDaDD6nEAglv0Bzhn59JBzhn5xI0Bzxt4xIBzuyniHAvBzhn59JBzxt4xIAl0Bzhn59JBzhn5xIABzhn59JAB6jDAqDyq8EAADQyjDDaqzEAAUDi6yDAABq8EANAcvDzqhHAAAUDi6mGDxynEAADI6nEGDX6sDDV6tEDmy4DDkypGAAgl0Bzkn59JBzkn5xIABzkn59Jl0Bzkn59JBzkn5xIABzkn59JADQynEDIymGADCypGDzqxFAl0Bz0t4xIBzuyziHABz0t4xIADi6nEDcqxFDqqpGDoqtEDeinBDwi0FAAuFADX64DDY6yDDmysDDnyjDAABJAADByjDA") (by decide +kernel)
theorem r303 : batch 303 304 := oneBatch 303 (nTree "9-7______9vNBAAVZgiDi64GAAovDt68EADl6zEBytBAqDwytBAnDy64DAAGDZq2BALMPQBju6yiKBju6y2IABju6yiKPQBj-wz2IBjkv4lHABj-wz2IAPQBju6yiKBju6y2IABju6yiKABi5BABynBADu6zEDwqbDXqnBAAlDiy5BAADq64DDp6yDAAAoxDx68EAAGDhqyGADoqnBALYDy6sDDz6jDAAMPQBjr6yiKBjr6y2IABjr6yiKPQBj7wz2IBjkvslHABj7wz2IAYDy6sDDz6jDAAPQBjr6yiKBjr6y2IABjr6yiKADhy5BDYitBDfi8EAADl6zEBytBAiDwqzEADQ6zEDDiyGADXy5BB6jDABy5BAvxDx68EAADf6yGDhqeDmq2BAAA0DxytBAADiy5BDb6sDB6jDAAlDtqyGADiqeBytBADQ6yGDDizEDmytBB6yDAUAAaDc6yGADl6zEADwynBDU6sDDYitBAADhy2BDr6zEADnynBDV64DDmytEAAAZnDy64DAAGDZq2BDoqnBAAB0eAB6sD") (nTree "9-7______9vNBAAMVbhAiDi64DAAqDtysDADMytEDqq4GDUq8EAADuyjDDLyrCDVqnEAADqq4GADmysDDHyjDAAAqAQZeADg6pGAAGHUB9NB1KUB9LBlJAUBtMBzkn51GADkytEDui5BABynEADQ6mGDD6nEDfitBDti2BDlinBAAADti2BDeinBAAAZeADg6tEABZADMytEBypGADQ6mGB6nEAwAAxDxysDADf6yDDkqmGAB6pGABqyGAAZADM6pGB6tEABRALUAAcDd6yDArAGZDg6tEAAHBlIBzhn51GAB6mGAaDg6mGAAB1GABynEADCypGDLynEBymGADg6nEDsyjDAAAbnDyq4GAAGDZqmGDoqnEAAB0eABq8EAPDe6sDDty4DAAHDY6jDDW6nEDnyyDDlymGAAnDyq4GAAglv0Bzhn5hKBzhn51I0Bzxt41IBzuynmHAvBzhn5hKBzxt41IAl0Bzhn5hKBzhn51IABzhn5hKALAUjDi6yDADuyjDADLynEDpqyGDUqzEDoisDAADxyjDDpqyGDaqzEAAGDX6sDDmy4DAAQDf6jDDg6pGDuyyDDvytEAAnDzqyGAAglv0Bzkn5hKBzkn51I0Bz0t41IBzuyzmHAvBzkn5hKBz0t41IAl0Bzkn5hKBzkn51IABzkn5hKAQADV6pGDW6mGDkytEDlynEAAAB9D") (by decide +kernel)
theorem r304 : batch 304 305 := oneBatch 304 (nTree "9-_f7__e__3LkfEAQAVtDx6tEAAaDb6uCADj6yDABixFADL6kHDy6sDDni4DAAYfAvD26sDAAAPDe6kHAABypGAFABypGABZAADiy4DABqkHAAWAYDey0FADjypGBqhHADp6xFAABqsDADW6uCADy6sDDCqmGDnynEABjuyz6lBAAfDp6uCADU6sDADiy4DBqkHADp6yDADeynEDgi0FAAANAbhDiqsDDyqkHAADZqmGAByhHADPqpGDDixFDoqjDAAAdDdqmGAAByhHAr5D3i4DAAADBy0FBinEABinE") (nTree "9-_f7__e__3LkfEAQAWYeDi6hHADzqjDADty0FBynEAAuDxynEAADjq4DAB6yDAAGDJq0FAFDK6yDAABixFAB6yDAALAUDi6yDADtysDADqynEAGDJq0FDoqnEDPixFAHDJqhHDPikHDoisDAABjns4pwBAB6pGAAHDi6jDABy0FADhimGAAeDqqrCAB6pGADqynEDCq0FAB6yDAAZAnADyq4DABy0FADIysDBitEAcDmiuCABykHAB6xFAALATXDi6tEADoqnEDyixFABy4DADty4DDyq0FDoqnEAADyq0FBqnEAMABykHABB") (by decide +kernel)
theorem r305 : batch 305 306 := oneBatch 305 (nTree "9-_f7__e___LLHAEAWYfDi6kHAQADj6xFDk6tEAAAoDr68ED06uCAAB6yDAOAgDi64GD2ixFAADuyjDBynEADx6xFBqjDAAVgDi64GADuyhHDW6yDAADIy4DDCqsDDQ6mGDk6uCAADc6yGB6mGAOAVDi64GAAGsD0qzEDXqjDAB6sDADW6uCBqmGAD0i4GDnyrCADU6sDB6yDADk6tEDoqjDAATXzDxqpGAADNq8EDXqsDBinEAACBJADiy0FD2qmGAADXqsDAsD0qzEADnynEAjxBzkn5pFBz4m2tFxBzpmntFBzym-wFAByjDArDxiyDADNq8EDzixFBi4DADxyhHD0i4GDXqjDABy0F") (nTree "9-_f7__e___LLHAGTXeDi6tEADyixFADJy4DDBqyGDoqnEDZiyDAAA0D3ixFAAAB6yDADyixFABqyGAxDxy4DABiyDAAgD2q0FAADf6yDAEDE6pGAAbrBj55h_HBjt5kjIrBj55hjIBj55hnIAADqynEADa6pGDUq8EDYqyGAAAMAVxDxysDADf6yDADa6pGDyq8EDjqyGAAjDi6yDADqq4DDUq8EDzqyGAADa6pGDqynED2q8EAAUDi6yDDxynEAAD0qrCBiuCAQAeDi6pGAABynEABy0F") (by decide +kernel)
theorem r306 : batch 306 307 := oneBatch 306 (nTree "9-_f7__e_9_LBAAVZAgDi64GAAovDt68EADl6zEDM6tEDU6sDDW6yDDXypGAADM6tEDW6uCDCqzEAAsD0qzEAADWixFDUynEAAUfDi6mGAADuyjDBynEADk68EADXy4DDDiyGABynEAvDx68EAAaDc6yGAAB6sDAAjDi6yGAADHyjDDDiyDB6tEAUADr6zEADW6yGADCq8EDnyjDADhypGAAbDnyrCADW6yDBypGADk6sDDW6yDDnynEABi4G") (nTree "9-_f7__e_9_LBAAQAPAUuDxynEADa6pGABq4DAAeDi6pGADmq8EDHqyGBqjDADf6yDDtysDBq8EAVDi6pGAAD0qrCBiuCAYAjDi6hHAADrqjDABykHAAMAB6yDABRALAMAxDxysDAACiJB6yDAeDi6xFD2qzEAABy0FAMAnABykHABZABy0F") (by decide +kernel)
theorem r307 : batch 307 308 := oneBatch 307 (nTree "9-7f7__e___LJBAMAYiDiy0FArDzynEADXypGAByhHAAaD0itEADuiyGDCqpGAADF6xFByhHAHvDxiyGAADjypGADG6sDAAAjDi6yGAADj6xFDHyjDBiyDAAjDi6yGAADr68EDHyjDDp6tEAAAHgDiizEADp6yDAB68EADRy4DBinEAtDx6xFADc6yGABy4DADXyrCAAnyDxyhHAADyypGD0i4GDeyrCDgi4DAAAAgDi64GD26yDAAB68EAADxiyDADc6yGDeynEA") (nTree "9-7f7__e___LJBALAMAVxDxysDADf6yDADyq8EDjqyGDDqhHAAAjDi6yDADUq8EDCq0FDzqyGAAD2q8EDCixFDDikHAAB6yDAGPAxDxy4DADa6tEDyixFDZiyDAAeDi6tEAABitEAAeADrqjDBqzEABRAYADyitEABqzEADM6pGBq4DAHQAjDi6jDABymGAuDxymGAACiBDhimGAAAuADcq4DBq4GABZAAnADzimGABq4GADLynEBqjD") (by decide +kernel)
theorem r308 : batch 308 309 := oneBatch 308 (nTree "9-__-__Pb9_NgBAblnADuypGADmytEDYymGDeynEADF6yGDEy5BBibAAVDiy5BAAGoDt68EAAB6zEAB68EAByrCAAMDRy4DADHyyDDnynBADVq8EDW6yGB6zEADWizEDQyyDDuyrCAAYAjDwytEADQyjDDYymGAADtymGADTq8EDEy2BDFqeDPqxFDnynEBqzEAB6yG") (nTree "9-__-__Pb9_NgBAMXYAfiDi60FAAqDsq8EAAGDkqmGADMyxFBqjDADlqpGADLy0FBqsDABqmGADH6xFAD2q8ED1iyDAAAPDti2BAAByxFAAaAoDpquCAABqrCAB6pGAGPAUDi6uCAABqmGADD6rCADa6pGAByxFAQAVDi6rCAADAqrCBqpGAADb6mGABy0FAQAdD1i4DAADaqzEADAi5BAAEAB6pGABBABy0F") (by decide +kernel)
theorem r309 : batch 309 310 := oneBatch 309 (nTree "9-__-__Nb9_NBAAVZgAiDi64GAoDt68EAAB6zEAlDiy5BAAB68EAoDt68EAAB6zEAvDx68EAAADf6yGDhqeAAUAB6zEAHD1i5BDWi8EAB64DADVqzEAB6yD") (nTree "9-__-__Nb9_NBAAPAWAYAfD2qsDADe6kHADM6hHDW6mGAAkD3i2BAADa6hHDpyxFAAQAAHDJyyDAaADR6pGB6tEABRA4D2quCAAAB6sDABquCAZnDyi5BAADCiyDDDi4DAAnDzi2BAADQ6mGBquCAMAXYAfDi60FD2q8EAALeDi6xFD2qzEAADMi5BAAQDS6hHDg6pGAABrpuuywBAADi6tEADDqtEABjjj5zYAADa6pGDD6rCAByxFAQAByxFABZ") (by decide +kernel)
theorem r310 : batch 310 311 := oneBatch 310 (nTree "9-___9_uv9_PLIAEAOAVADr68EADmysDDM6tEAAUAaDc6yGAAcDDijDDhy2BAAB0kCADPinEDoitEDCqyGAADhy2BADJijDDoisDAAGZDyq0FAADDitEBq2BADW6yDDYihHAAQADp6tEADSijDDlihHDbitBD3isDAB7pmn3HABinEANARDTq4GABysDADdijDBq4DABinE") (nTree "9-___9_uv9_PLIAEAWnAuDxy0FAADe6kHAAAfAUADd6yDDg6mGAGDoqnEAByjDApDqqrCAAAB1kGABqmGADQyjDABRAUADV6pGDlynEADb6mGD3i2BADH6uCDBq4GAAAYDyqsDAABqmGAdkqAADd6uCADP6tED3iyDABqnEABq4GAAhD2qpGAADX6sDADT60FB6yDADoqnEAFDKyjDAABt0GAbAiDi6sDD3ijDAADBq4GAAB60F") (by decide +kernel)
theorem r311 : batch 311 312 := oneBatch 311 (nTree "9-___9_uv9-PHAAQVAoDv6tEAABq5BAAUAaDc6yGADDitEADhy2BAABsjCADhy2BADJijDDCq2BBitBAGZDyq0FAADDitEBq2BADW6yDDYihHAAgnAD26yDAADK6yGAADr68EDIysDDwytBADiizEDCq4DAAAGDxq4DABi0FAB68E") (nTree "9-___9_uv9-PHAAPAWnAuDxy0FAADe6kHBqsDAAfAUADd6yDDg6mGADCqnEAVAByjDABkeABqmGADQyjDABRAUADV6pGDlynEADb6mGDd6uCD3i2BAAAYDyqsDAABqmGAAguD2q4DAAADTyhHDnyjDDfitEADX64DB6pGACiJDBq8EDaqjDAAeD2qjDAABi5B") (by decide +kernel)
theorem r312 : batch 312 313 := oneBatch 312 (nTree "9-__39_vv9_PBAAUAaADc6yGAGLDYyyDADPqtBADxq4GD3qyGAAHDYijDDPinEADxq4GD3ytEAADhqtBADxq5BDyqxFDtyuCAADYyyDADTinEAB68EAcDby2BAADCqeADr68EDsysDDTimGDwytBAAVADr68EAGDmq4DDPqpGADYymGBqyGADIysDDwytBABymGAGbDyqhHAABq2BADYihHBytE") (nTree "9-__39_vv9_PBAAPAWnAuDxy0FAADe6kHDMitBAAQAVDxytEAAB6mGADQynEABRAUADV6pGDb6mGDpytEDlynEAB64DAD0quCADUqsDDjqyDAAQADU6hHDR6pGABZAD2qrCAADI60FDHyhHDXipGDninEA") (by decide +kernel)
theorem r313 : batch 313 314 := oneBatch 313 (nTree "9-__39_vv9-PBAAUAaADc6yGAGLDYyyDADPqtBADxq4GD3qyGAAHDYijDDPinEADxq4GD3ytEAADhqtBADxq5BDyqxFDtyuCAADYyyDADTinEAB68EAcDby2BAAoADCqtBDr68EDsysDDTimGDwytBAADJq8EAAVADr68EAAGDmq4DDPqpGADYymGBqyGADIysDDwytBABymGAGbDyqhHAABq2BADYihHBytE") (nTree "9-__39_vv9-PBAAPAWnAuDxy0FAADe6kHDMitBAAQAVDxytEAAB6mGADQynEABRAUADV6pGDb6mGDpytEDlynEAB64DAYDyqsDAABqmGAQADU6hHDR6pGABZAMYDb60FAAB64DAByhH") (by decide +kernel)
theorem r314 : batch 314 315 := oneBatch 314 (nTree "9-__39_uv9_PHAAFAVADwytBADIysDADr68EDCqpGADiinBDzikHAAUADc6yGAGHDYijDDPinEABqyGADhy2BAABkkCADYijDBinEAGZDyq0FAABq2BADYihHBi0FATAWDxq5BADaqtBDkqhHAABqpGAgD2q2BAABijDADMijDDLq4DDlihHBitB") (nTree "9-__39_uv9_PHAAPAWnAuDxy0FAADe6kHBqsDAAfAAUDi6mGAABqmGADQyjDABRAUADV6pGDb6mGDlynEADBq4GBqmGAAYDyqsDAABqmGAAguD2q4DAAADTyhHDnyjDADX64DB6hHACiJDBq8EDaqjDAAeDi6hHD2qjDAABi5B") (by decide +kernel)
theorem r315 : batch 315 316 := oneBatch 315 (nTree "9-__39_uv9-PHAAFAVADwytBADIysDADr68EDCqpGADiinBDzikHAAUADc6yGAGHDYijDDPinEABqyGADhy2BAAB8iCADYijDBinEAGZDyq0FAABq2BADYihHBi0FATAWDxq5BADaqtBDkqhHAABqpGAgD2q2BAABijDADMijDDLq4DDlihHBitB") (nTree "9-__39_uv9-PHAAPAWnAuDxy0FAADe6kHBqsDAAfAAUDi6mGAABqmGADQyjDABRAUADV6pGDb6mGDlynEADBq4GBqmGAAYDyqsDAABqmGAAguD2q4DAAADTyhHDnyjDADX64DB6hHACiJDBq8EDaqjDAAeDi6hHD2qjDAABi5B") (by decide +kernel)
theorem r316 : batch 316 317 := oneBatch 316 (nTree "9-_f39_uv9_PUJAGZgqAD2q0FAAEARDTq8EADXqtBBy2BADSijDABinEABq4DAAiDiq8EAABq4GAAHcABijDADliyGDwytBAB68EAbeADhqtBAALADxq5BAAB0jCADR68EBq4GADwq5BAADQy2BAAATWDhqtBAAB6yGADK6yGDNq4GABqpGADK6yGABijDAcApvD2ihHAAADTiyGADEy2BDGinBABijDAAlDiinBAADwytBABktCADni2BABytBAADK68EADSijDBinEAAgDiizEAADA68EDliyGDwytBA") (nTree "9-_f39_uv9_PUJAEAZguD2q4DAAQDg6pGAAADT60FDX64DDnyjDABy0FAAeAvD2qjDAADLinBAAC3JDBq8EAAAeDi6hHAABi5BAApD3inBADqynEDrqjDAADSy0FD3i2BAFAMDb60FDd64DAAByhHAB0KAAblyD3ipGAADT60FB64DAABqzEAAD2q4GADe60FDHyhHAArD2qzEADuyjDDwinEAADT60FD2q8EAB0R") (by decide +kernel)
theorem r317 : batch 317 318 := oneBatch 317 (nTree "9-_f39_uv9-PUJAGZgqAD2q0FAAEARDTq8EADXqtBBy2BADSijDABinEABq4DAAiDiq8EAABq4GAAHcABijDADliyGDwytBAB68EAbeADhqtBAALADxq5BAABsiCADR68EBq4GADwq5BAADQy2BAAATWDhqtBAAB6yGADK6yGDNq4GABqpGADK6yGABijDAcApvD2ihHAAADTiyGADEy2BDGinBABijDAAlDiinBAADwytBAB8sCADni2BABytBAD2itBADSijDDTinEDK68EDwi0FAAAgDiizEAADA68EDliyGDwytBA") (nTree "9-_f39_uv9-PUJAEAZguD2q4DAAQDg6pGAAADT60FDX64DDnyjDABy0FAAeAvD2qjDAADLinBAAC3JDBq8EAAAeDi6hHAABi5BAApD3inBADqynEDrqjDAADSy0FD3i2BAFAMDb60FDd64DAAByhHABsKAAblyD3ipGAADT60FB64DAABqzEAAD2q4GADe60FDHyhHAArD2qzEADuyjDDwinEAADT60FD2q8EABsR") (by decide +kernel)
theorem r318 : batch 318 319 := oneBatch 318 (nTree "9-7__9_uvf_PIBAXAYfiDiy0FAADjykHABysDAAnDtykHAB6xFAHDriyGDvimGAAeDi6hHAAB68EAAuADtykHAB6xFAADc6yGADDinEADhqtBAABlrHAVADtysDDEytBAABRAAGAD1q2BD0qyGAAB6yD") (nTree "9-7__9_uvf_PIBAVAbhiDi64DAADjq4GABq8EADQyjDADjipGDCihHDwitEADMitBBz4m2xHAUDnyjDABq8EAAfABqyGABRAALAYDyq8EADnqzEAADdqyGAADCq0FADg6mGAB8kCAC3ZDL6sDA") (by decide +kernel)
theorem r319 : batch 319 320 := oneBatch 319 (nTree "9-7__9_uv9_PLIAEAOAVADr68EADmysDDM6tEAAUAAaDc6yGADDinEADhy2BABskCADdijDDhy2BAAAanDz6yDAADDitEDCq2BAAD1q2BBymGAQADp6tEADSijDDbitBD3isDAABinEANADNq4GADdijDDginEBq4DABiuC") (nTree "9-7__9_uv9_PLIAEAUApuDxynEAADUinBAAfDg6mGAAYDyitBAADCijDADd6yDBtkGADVq4DD3itBADH6uCDBq4GAAAYAfD2q8EAADMi5BBipGAdABqmGABRAdkqAADd6uCADP6tED3iyDAABq4GAAhD2qpGAADX6sDAB6yDADoqnEAFDKyjDAABl0GAALAB6tEABq4G") (by decide +kernel)
theorem r320 : batch 320 321 := oneBatch 320 (nTree "9-7__9_uv9-PHAAQVAoDv6tEAABq5BAAUAAaDc6yGADDinEADhy2BAABkjCADdijDDhy2BAAAanDz6yDAADDitEDCq2BAABq2BAgnAD26yDAADK6yGAADr68EDIysDDwytBADiizEDCq4DAAAGDxq4DAABinEAB68E") (nTree "9-7__9_uv9-PHAAQVAZeADg6pGADlynEAD2q4DDUitBAAAgD2q4DAABi5BAUDlynEADb6mGDd6uCD3i2BAAAdABqmGABRAAYDyq8EAAAGDdqmGDgiyDABqnEADd6yDDg6mGAB8dAPAAUADb6mGABynEAAnDzi2BAADCqmGDIqpGAAAuD2q4DAADBitEAABJ") (by decide +kernel)
theorem r321 : batch 321 322 := oneBatch 321 (nTree "9-7_39_vvf_PYAAHfsvD2itBAASDwieADk68EDIysDDjymGDfyuCAADS6hHBisDAAQAD3isDADOizEDIinEAAnuDx60FAAABqtBADIysDDCq4DDwytBAABt1HAAtDxq5BADcq2BADHqtEBinEADL60FDNq4GDOiyGDIimGAAAWAeDi6hHAApDOiyGDvimGABq5BADL60FDK68EDCqpGBisDADK6yGD3isDAAAUADc6yGADU6hHADHqtEDhqtBADxq5BDtyuCAADjymGDmyuCA") (nTree "9-7_39_vvf_PYAAQAVAZeDi6pGAADji5BABytEADpytEADlynEADb6mGDBqzEDJqxFD3itBAAAPAUDi6mGAABqyGADUq8EDHqnEDDqtEADcq0FB74m23HAoAAv2D2qsDADQynEAADdqhHDqqrCADBqzEADoqnEBthHAUAuDxynED2qrCAAAB6sDADjq4DDCqmGDIqpGABz8sy3HAAhAuD2qpGADByjDAABJABq4D") (by decide +kernel)
theorem r322 : batch 322 323 := oneBatch 322 (nTree "9-7_39_uvf_PIBAXAYfiDiy0FAADjykHABysDAAnDtykHADHyhHBytBAeDi6hHAAB68EAAuADtykHADHyhHBytBAADc6yGDDinEADhqtBAAB9qHAVADtysDDEytBAABRAAGAD1q2BD0qyGAABymG") (nTree "9-7_39_uvf_PIBAVAbhiDi64DAADjq4GABq8EADQyjDADjipGDCihHABitBAUDnyjDABq8EAAfABqyGABRAAPAUDi6mGAAAYDyqsDAABqyGAC2ZAADUq8EDcq0FDdqyGBqnE") (by decide +kernel)
theorem r323 : batch 323 324 := oneBatch 323 (nTree "9-7_39_uv9_PHBAMVADtysDADEytBACDRABizEAAUADc6yGADDinEADhy2BAAB8jCAAGAD1q2BD0qyGAABymGAQADiijDADCqpGDwytBADr68EBymGADr68EDCq4DDwi2BADQy2BBinB") (nTree "9-7_39_uv9_PHBAUAryDxyjDAADUqzEAAVAAbDd64DABq8EAD2qyGAEAQDg6pGAAPDvynEAAABtjEAABkSAAB6mGAAMYAfD2q8EAADMi5BBipGAdABqmGABRAnDzqyGAADCqmGDMi4DA") (by decide +kernel)
theorem r324 : batch 324 325 := oneBatch 324 (nTree "9-7_39_uv9-PHBAMVADtysDADEytBACDRABizEAAUADc6yGADDinEADhy2BAAB0iCAAGABq2BABymGAQADiijDADCqpGDwytBADr68EBymGADr68EDCq4DDwi2BADQy2BBinB") (nTree "9-7_39_uv9-PHBAUAryDxyjDAADUqzEAAAVAAbDd64DABq8EAD2qyGAEAQDg6pGAAPDvynEAAAB9iEAAB8RAAB6mGAAMYAfD2q8EAADMi5BBipGAdABqmGABRAnDzqyGAADCqmGDMi4DA") (by decide +kernel)
theorem r325 : batch 325 326 := oneBatch 325 (nTree "9-7f39_uv9_PHBAIAVADwytBAADr68EDCq4DAMADiinBAABjknt70BAAaDf6yGAAB1tGAUADc6yGDhy2BADDijDAABrkn570BAAHAD1q2BD0qyGAAB9pHAGANABq8EAD3qyGAbrBjyj55uBBjsjt5erBjyj55uBBjsjt5eCDRABizE") (nTree "9-7f39_uv9_PHBAUAryDxyjDAADUqzEAAAVDX64DAD2q8EAEAQDg6pGAAPDvynEAAABljEAABjknt50BAADCqnEAglBjjr47uBBj4rs7elBjjr47uBBj4rs7eAAMAYDyq8EAAAHpDqqpGAAAABj4j57tBAv0Bjyj57uBBjsjt7e0Bjyj57uBBjsjt7eAC3RAABi5B") (by decide +kernel)
theorem r326 : batch 326 327 := oneBatch 326 (nTree "9-7f39_uv9-PJCARAZgiDiq8EAADrq4GADmq4DDHqpGAAAoADxq4GADhqyGDDi8EAABrkn5_0BAAADDijDDhy2BAALABytBAAB9vGAAvDxq4GAAB6yGAAUDi6yGAABq4DAJDxq5BADaqtBAACDJDxq4DA") (nTree "9-7f39_uv9-PJCALAZeAsAD2qnEAAEAQDg6pGAABynEADX64DDnyjDAABjknt90BAAEADR6pGADBqyGDUqjDDLi2BAAFABqzEAB1fAAgD2q4DAADMi5BAAAUApD3inBADqynEDrqjDAAD3i2BADBqzEABrkn590BAAQADDi4DAv0Bjyj5_uBBjsjt_e0Bjyj5_uBBjsjt_eABRAVAiDi64DAABq4GAC3ZAABitB") (by decide +kernel)
theorem r327 : batch 327 328 := oneBatch 327 (nTree "9-_____t__9O0BAIAUcflDiy2BAnDtymGADCqbDDieAADr68EDL6nEDwynBDV6rCD1yuCAArADxynBAADmyuCADVqnEBqnBAvDxieD2itBAADfyuCAA0DxynBAAHDoi8EADhqeDVq0FBipGADV6rCADhqeD1qnBAADjykHBysDA0DxynBAADoitEADcqeDV6rCBipGAApD2ipGADCqeDRibDvimGDui4GAABykHAVADr68EADV64GDj60FABysDAZDj64DDl6rCAABqyGAMAXxDxykHAADeq8EDmq0FDoqnEAAADdipGBitEAqDtysDAABipGADLqrCDVqnEAAlDtymGDZi4GAABi8E") (nTree "9-_____t__9O0BAMALUyDxyjDAADU6xFADd64DDg6mGBquCAAbDdq4GAB60FADT60FDL6uCDD6rCBq8EAAYDzqzEADS6kHDT60FDrqsDDmq8EBquCADdq4GAByhHAViDi64DADjq4GDUq8ED1irCAADjq4GDrqkHDbq8EADM6hHDwitEAdBzknttKBzknttKADDyyDDjq4GDUq8EAALAUjDi6yDAByhHADAqsDAAADU6kHDMytEDWquCAAnADyipGABBADMytEBqsD") (by decide +kernel)
theorem r328 : batch 328 329 := oneBatch 328 (nTree "9-_____t__8OZAAZeApDq6rCAAGDcq2BDXqnBADQy2BDPinBBitBADK68EBitBAAGDXqnBADsqnEDcq2BDbitBD3qyGAAcDbitBAB64DADc64DBitEAAGRDwqzEADIykHDR68EDJq4GDYymGBqyGADgqyDBqjDADYyuCADR64GDS60FDTykHDl6nEDwynBAAqD3qyDADpq2BAADDi5BDrqnBD3qjDAB60F") (nTree "9-_____t__8OZAAPAQVtDxytEAADU6hHADd64DDg6pGDcqyDAAAaDgi2BAB6kHADS6kHDC6uCDI6rCBinBAAYDyitBADS6kHDT60FDlinBDwinEAADgi2BAByxFAUfDi6mGADjqyDDUinBAADji2BDeinBDwi0FADH6xFDrqjDABzknttKADCypGDji2BDUinBAAYeADzqjDACiJADB60FB6pGADByjDAAAMADdq4GAByhHADcqyDDhipGAB6yD") (by decide +kernel)
theorem r329 : batch 329 330 := oneBatch 329 (nTree "9-_f7___7_9OLIAEAWYDi6kHAoDr6sDADW6uCADni2BBipGAdD1q2BADNqzEADqi2BDWi0FNBkZB8YADNqbDOieDni0FBqjDAAVDiy4DAGoD06uCADt68EDwqbDJqkHDmq2BDnyrCBqjDArD1yrCADqynBDrqbBqzEABqbAD06uCADt68EDnyrCABieAB6mGAUADK64GDW6mGABirCAAYDk6sDDnynEADZipGBqzEAGDkqkHD0qzED1qjDAAD06uCDni0FABt-FAFAXDiy0FAADtq4GDXqkHAD0qmGDnynEAABkcADXy4DDZquCACDJAdDiquCD0qmGD1qyDAADiqsDBqkH") (nTree "9-_f7___7_9OLIAFALUjDi6yDADjyhHADsysDD0qrCD1iuCAAEADa6pGACxZADSy0FDTykHBysDADXq4GADsq8EADP6tEBykHAAnDzqyGADSy0FDTykHDcq4DDXq4GBqrCADsq8EADf6xFDlqjDAAVxDxysDADjq4GDUq8EDcq0FAADqq4GDUq8EDcq0FADM6pGDhipGABjh_k3JADD6jDDty4DDjq4GDUq8EDcq0FAANQAWDi6jDADsyyDD1isDAADsyuCDlikHD1isDAABy0FADxyrCADa6tEDlikHA") (by decide +kernel)
theorem r330 : batch 330 331 := oneBatch 330 (nTree "9-7____t__9OLIAEAWAnDx60FAAZDc64DADl6rCABitEAsD1qnBADNqyGADbinBDlipGB0WADdipGBq2BAAVDxysDAGZD06rCADe64GDhqeBq2BAcD1yuCADby2BDcqeDDipGBqyGABqeAD06rCADe64GDhibBi5BADCq4DB6nEAUADK68EDl6nEABqrCAAZDj64DAD06rCADCq2BDDi5BDYyuCAADlipGBitEAFAXDxykHADeq8EADYymGAD0ipGDmqyDAB0bADmysDBqrCCDJAsDxqrCD0qnED1qjDAADxq4DDdipGDgqyDAB0lC") (nTree "9-7____t__9OLIAFALUyDxyjDAADUqzEADd64DDg6mGD0quCDhipGD1irCAAEADpytEACiRAB64DADmq8EADdq4GADP6tEAAAYDzqzEADrqsDDmq8EBquCADdq4GADWqyDBipGAiDi6sDADjq4GDrqkHDUq8ED1irCAADjq4GDrqkHDbq8EADM6pGDwitEAdBzknt1KBzknt1KANAQADxyyDADd6jDADgi4DAEDEquCDUitBAAsB0oCB0lCAB6mGAB6uC") (by decide +kernel)
theorem r331 : batch 331 332 := oneBatch 331 (nTree "9-7____t__8OLIAEAWAnDx60FAAZDc64DADl6rCDDitEAAsD1qnBAABinBAAVDxysDAGZD06rCADe64GADby2BLQBtuEB9tEQBluEB1tEAcD1yuCADby2BAABipGAB6rCADCq4DB6nEAUADK68EDl6nEAD2i5BBqyDAAZDj64DAD06rCAABltEADlipGBitEAFAXDxykHADeq8EADYymGABipGADmysDBipGCDJAsD0qnED1qjDAADxq4DAB1uE") (nTree "9-7____t__8OLIAFALUyDxyjDAADUqzEADd64DDg6mGDhipGAAEADpytEACiRAB64DADmq8EADdq4GADP6tEAAAYDzqzEADrqsDDmq8EADd64DDV6pGBytEADdq4GADWqyDBipGAiDi6sDADjq4GDrqkHDUq8EAADjq4GDrqkHDbq8EADM6pGDwitEABzknt1KANAQADxyyDADd6jDADgi4DAEDUitBAABsoCAB6mGAB6uC") (by decide +kernel)
theorem r332 : batch 332 333 := oneBatch 332 (nTree "9-_f7__e___PLHAEAWYfDi6kHAQADj6xFDk6tEAADBytBDCq5BAAOAgDi64GD2ixFAADuyjDDwytBAADx6xFD3qjDAAAVgDi64GADuyhHDwytBDW6yDAADIy4DDCqsDDQ6mGDhy5BDk6uCAADc6yGB6mGAOAVDi64GAAGdD1q2BADkqkHDjypGDUynEDDi4GBqzEADk6uCBitEAD1itBD0i4GAADk6tEAaDb6mGAB6yDA5D2q2BD3i4DAAeuBkaB0ZuB8ZBsZATXzDxqpGAADNq8EDXqsDBinEAACBJADiy0FD2qmGAADXqsDArDuyjDAD2qmGBynEAA4D2qmGD3i4GAAjxB0dB0cxBsdBscArDxiyDADNq8EDzixFD1i4DAADxyhHABy0F") (nTree "9-_f7__e___PLHAGTXeDi6tEAANDty4DDyq0FAAD0qnEADqynEDUqjDDwixFBikHAA0D3ixFAADqynEDJq0FADBq8EAaoB8JB8IoBsJBsIAANgD2q0FAADjy0FDIysDBy4DADf6yDBq8EAA2D3ixFADQ6yDDRysDDSy4DDUq8EDcq0FDjqyGAAVDxysDAABqyGAxDxy4DAD1iyDADf6jDDcq0FBqhHADAi5BAD2q0FDfitEAAbrBkRB0PrB0QBkPAAMAVxDxysDADf6yDADa6pGDyq8EDjqyGBinBAjDi6yDADqq4DDUq8EDzqyGDMi5BAADa6pGDqynED2q8EBi5BAUDi6yDDxynEAAD0qrCD1iuCAAQAeDi6pGAABynEAeDi6xFD2qzEAABy0F") (by decide +kernel)
theorem r333 : batch 333 334 := oneBatch 333 (nTree "9-_f7__e__-PLHAEAWYfDi6kHAQADj6xFDk6tEAADBytBDCq5BAAOAgDi64GD2ixFAADuyjDDwytBAADx6xFD3qjDAAAVgDi64GADuyhHDwytBDW6yDAADIy4DDCqsDDQ6mGDhy5BDk6uCDDitBAADc6yGB6mGAOAVDi64GAAGdD1q2BAADU6sDBqkHADW6uCDni5BBitBADk6tEAD3qjDADW6yDBq2BATXzDxqpGAADNq8EDXqsDBinEAACBJADiy0FD2qmGAADXqsDAD2qmGD3qzEAArDxiyDD3i4DAADxyhHD2itED3i4GA") (nTree "9-_f7__e__-PLHAGTXeDi6tEAANDty4DDyq0FAABqnEAA0D3ixFAADqynEDJq0FADBq8EAaoB0JB0IoBkJBkIAAxD3iyDAACiJDcq4DAAA2D3ixFADQ6yDDRysDDSy4DDUq8EDcq0FDjqyGAAVDxysDAABqyGAxDxy4DD3iyDAADAi5BAD2q0FDfitEAAbrB8QBsPrBsQB8OAAMAVxDxysDADf6yDADa6pGDyq8EDjqyGBinBAjDi6yDADqq4DDUq8EDzqyGDMi5BAADa6pGDqynED2q8EBi5BAUDi6yDDxynEAADDqpGAAQAeDi6pGAABynEAeDi6xFD2qzEAABy0F") (by decide +kernel)
theorem r334 : batch 334 335 := oneBatch 334 (nTree "9-_f7__e_9_PBAAVZAgDi64GAAovDt68EADl6zEDM6tEBytBADM6tEDW6uCAApAB6zEADmytBBynBAUfDi6mGAADuyjDDwytBAADk68EDwytBADXy4DDDinEAjuBl7HBl5HuBl6HBl4HAvDx68EAAaDc6yGAABy5BAAjDi6yGAAB6tEAUADhy2BDr6zEADW6yGDnynBADCq8EexBtrIB9lIxBtqIB9kIAYADk6sDDW6yDDXypGDnynEABq2BAB6uC") (nTree "9-_f7__e_9_PBAAQAPAUuDxynEADa6pGABq4DAD3i5BADH6yDDa6pGAAVDi6pGAAD0qrCD1iuCAAYAjDi6hHD3itBAADrqjDABykHAAMAB6yDABRALAMAxDxysDAACiJB6yDAeDi6xFD2qzEAABy0FAMAnABykHABZABy0F") (by decide +kernel)
theorem r335 : batch 335 336 := oneBatch 335 (nTree "9-_f7__e_9-PBAAVZAgDi64GAAovDt68EADl6zEDM6tEBytBADM6tEDW6uCAApAB6zEABytBAUfDi6mGAADuyjDDwytBAADk68EDwytBADXy4DDDinEAjuB16HB14HuB15HB13HAvDx68EAAaDc6yGAABy5BAAjDi6yGAAB6tEAUADhy2BDr6zEADW6yGDnynBADCq8EexB9qIBtlIxB9pIBtkIAYADk6sDDW6yDDXypGDnynEABq2BAB6uC") (nTree "9-_f7__e_9-PBAAQAPAUuDxynEADa6pGABq4DAD3i5BADH6yDDa6pGAAVDi6pGAAnDyq4DDzqyGAAADDqpGDCqnEAAYAjDi6hHD3itBAADrqjDABykHAAMAB6yDABRALAMAxDxysDAACiJB6yDAeDi6xFD2qzEAABy0FAMAnABykHABZABy0F") (by decide +kernel)
theorem r336 : batch 336 337 := oneBatch 336 (nTree "9-7f7__e___PLHAEAWAYfDi6kHAGDwq5BADkqpGDZq2BDXqjDAADwytBADr68EDjyhHByjDAG0Dxq5BAADK64GDNq8EDj6yDAAAgDi64GD2q2BAADk68EDjyhHDl6zEByjDAgDi64GD2i5BAADt68EDuyjDDwytBAAAyDxyhHADc64GDhy5BADIy4DDCqsDB6mGAAADiy4DABytBAOAVDi64GDxytBAAGAD1q2BD0i4GAAB6uCADW6mGDk6tED2q2BBi4DATARDiq8EADtq4GDuyhHDvqpGAACDJADiqsDDxiyDAABqmG") (nTree "9-7f7__e___PLHAGTAeDi6tEADty4DDyq0FAAAxDxy4DADcq0FBixFAAgD2q0FAADlynEDMi5BBitEAu4D2qpGADtiyDDfisDADAi5BAAAAUDxynEAADjq4DDUqjDDBiuCBiyDADBqyGADa6pGDyi5BDWi2BBinBAAMAVxDxysDADf6yDADa6pGDyq8EDjqyGDDqhHBinBAjDi6yDADqq4DDUq8EDzqyGDMi5BAADa6pGDqynED2q8EBi5BAUDi6yDDxynEAAD0qrCD1iuCAAQAeDi6pGAABynEAeD2qzEAABitE") (by decide +kernel)
theorem r337 : batch 337 338 := oneBatch 337 (nTree "9-7f7__e__-PLHAEAWAYfDi6kHAGDwq5BADkqpGDZq2BDXqjDAADwytBDW6uCDritBADj6xFByjDAG0Dxq5BAADK64GDNq8EDj6yDAAAgDi64GD2q2BAADk68EDjyhHDl6zEByjDAgDi64GD2i5BAADt68EDuyjDDwytBAAAyDxyhHADc64GDhy5BADIy4DDCqsDB6mGAAADiy4DABytBAOAVDi64GDxytBAAGADkqmGDWitEBq2BADU6sDDj6yDAADW6mGDk6tED2q2BBi4DATARDiq8EADtq4GDuyhHDvqpGAACDJADiqsDDxiyDAABqmG") (nTree "9-7f7__e__-PLHAGTAeDi6tEADty4DDyq0FAAAxDxy4DADcq0FBixFAAgD2q0FAADlynEDMi5BBitEAuD2qpGADtiyDDfisDADAi5BAADBqyGDaqnEABi5BAAMAVxDxysDADf6yDADa6pGDyq8EDjqyGDDqhHBinBAjDi6yDADqq4DDUq8EDzqyGDMi5BAADa6pGDqynED2q8EBi5BAUDi6yDDxynEAAADjq4DDUq8EAAQAeDi6pGAABynEAeD2qzEAABitE") (by decide +kernel)
theorem r338 : batch 338 339 := oneBatch 338 (nTree "9-7f7__e_9_PLHAEAOAVgDi64GADwytBAByjDAA0DxytBADb6mGAAUfDi6mGAADk68EDl6zEByjDADXy5BDk68EADDinEjuB96HB94HuB95HB93HAUADW6mGDhy2BDr6zEDnyjDADCq8EexBlrIB1lIxBlqIB1kIAAYADk6sDDW6yDDXypGDnynEABq2BAB6uCAafDi6mGADPq5BB6yDAD3qjDADaqtBDk6tEBq5BAoDx6tED2qmGAA5D2q2BD3i4DAAAADiqsDDxiyDAATARDiq8EADtq4GDvqpGAACDJADiqsDDxiyDAABqmG") (nTree "9-7f7__e_9_PLHAGTAeDi6tEADty4DADBqyGAAAxDxy4DADcq4DDMi5BDWi2BDlinBAAAgADqq4DDIq8EDYqyGAADlynEDMi5BBitEAu4D2qpGADtiyDDfisDADAi5BAAAAUDxynEAADjq4DDUqjDDBiuCBiyDADBqyGADa6pGBi5BAAMAVxDxysDADf6yDADa6pGDcq4DBq4GAD2qyGADf6yDDM6pGAAUDi6yDDxynEAAD0qrCD1iuCAAQAeDi6pGAABynEAgD2q4DAABitE") (by decide +kernel)
theorem r339 : batch 339 340 := oneBatch 339 (nTree "9-7f7__e_9-PLHAEAOAVgDi64GADwytBAByjDAA0DxytBADb6mGDCqzEAAUfDi6mGAADk68EDl6zEByjDADXy5BDk68EADDinEjuBt6HBt4HuBt5HBt3HAUADW6mGDhy2BDr6zEDnyjDADCq8EexB1qIBllIxB1pIBlkIAAYADk6sDDW6yDDXypGDnynEABq2BAB6uCAafDi6mGADPq5BB6yDAD3qjDADaqtBDk6tEBq5BAD2q2BD3i4DAATARDiq8EADtq4GDvqpGAACDJADiqsDDxiyDAABqmG") (nTree "9-7f7__e_9-PLHAGTAeDi6tEADty4DADBqyGAAAxDxy4DADcq4DDMi5BDWi2BDlinBAAAgADqq4DDIq8EDYqyGAADlynEDMi5BBitEAuD2qpGADtiyDDfisDADAi5BAADBqyGDaqnEABi5BAAMAVxDxysDADf6yDADa6pGDcq4DBq4GAD2qyGADf6yDDM6pGAAUDi6yDDxynEAAADjq4DDUq8EAAQAeDi6pGAABynEAgD2q4DAABitE") (by decide +kernel)
theorem r340 : batch 340 341 := oneBatch 340 (nTree "9__f7__e__3PLHAEAWYfDi6kHAoDy6sDDW6uCAB6xFADM6xFDBy8EAAgADj6yDAByzEAQADj6xFB6tEABytBAQADx6xFAAGMDdy4DAABy5BAMDdy4DAABy5BAD2yyGABy4DAVADk6tEAFDOyhHADUy0FDXy4DDW6mGBy2BAaDb6mGDz6yDAAD1q2BAeuB7ym7wJB72x80JuB7y740JB7u6y4JAaDk6uCADz6yDDDitEADXy4GBy8EAFDyy8EDjyyGDnyzED1yeAADkqmGD1q2BAB7y74oJATXzDxqpGAADXqsDBinEAACBJDdqmGAADXqsDDZqmGAADdqmGAByhH") (nTree "9__f7__e__3PLHAGTXeDi6tEADoqnEADty4DDOyyGDqymGDyq0FDzqhHAAA0D3ixFAADKyzEDqynEDJq0FAaoBrkn5zJBr0t43JoBrkn53JBrkn57JANgDi68ED2q0FAADjy0FBy4DAODR64GADW6yGDB6yDDjy0FByzEADqy0FBi5BA2D3ixFADSy4DDcq0FAAWDxy4DAADAqjDDDqhHDoqnEDBimGDZiyGAAxDxy4DADaqnEDNizED1iyDAADryyGDAi5BD0i4GAAAOVgDi64GADty8EADlyzEDqq4DDMi5BAADQynEAB6pGAUDi6yDDxynEAABqrCAWuDxy0FAADa6hHDyq4DDzinBAADaqjDD3inBAaHDJ6jDAABr4m2rJAB6jDADa6xFDDyyGDqynEA") (by decide +kernel)
theorem r341 : batch 341 342 := oneBatch 341 (nTree "9__f7__e_93PKJFMAVbiDiy4DAnADqy4GADHyjDDmy8EDOypGD1yrCAAAoDp6uCAADNynBBybAuD2y4GAABqtBAAlDiqtBD3qhHAADHyjDDDiyDB6tEAID2yeADQy2BAHDPinEADniyDB6tEAB6tEABy8EAARUADhy2BADnynBADCqsDDW6mGD2y4GAAD1yeADjy4GDUy8EAABqsDAUyDxyjDAAAbDhy5BD1ybAAB6yDAAA0DxytBAADc6yDDayzEAADwytBADXy5BDMiyDDZi5BAAAfAAovD26sDAAATDhinBABinEABqsDAAWDiqsDADMiyDDW6yDD1qnBAADW6yDD1itBAUAeuB7ym70JB7mm-4JuB7ym74JB7ym7oKAB7y74sJACCZAoDx6tED3qhHAADc6yDDaqnBA") (nTree "9__f7__e_93PKJEAVZAgDi64GAAoDty8EADlyzEDqq4DDMi5BAAByzEAQAeDi6pGAADty0FBynEAAnABy0FABZAvDxy8EADf6yGDhiyGAAAjAB6hHABRAHWDi6jDAABqrCAUADc6yGDH6yDDryzEDLynEAABqrCASjqA0D3itEADT6xFAB6yDADi6xFADIykHDYimGAAB68EAADZqpGAXDN68EDxyyGAB6tEADtysDBqnEADi6jDDZqpGADtysDBymG") (by decide +kernel)
theorem r342 : batch 342 343 := oneBatch 342 (nTree "9_7f7__e__3PJAAPAYfDi6kHAoDy6sDADW6yDDByeAB6xFAAbD1qnBADDiyDDpq5BDBy8EAAB6xFAG0Dxq5BAADj6yDAByzEAAeDiy5BD2yzEAADjyhHDKyjDDMiyDBqpGAeDiy5BD2yzEAADjyhHDKyjDDMiyDDwytBAAGhDiqsDADqy4GADM6xFDHyjDB6yDABy5BAQADx6xFAAMDdy4DAABy5BADIy4GDc6yDByyGAntDx6xFAADz6yDDb6uCDdqmGD1q2BAAAlDiqtBAABynBAADxyjDD2yzEA") (nTree "9_7f7__e__3PJAAOVZAgDi64GAAoDty8EADlyzEDqq4DDMi5BDCixFAAByzEAQAeDi6pGAABynEAALABy4DABZAvDxy8EADf6yGDhiyGAAAMAB6jDABRADD6jDDryzEDLynEAAZAGgDi68EADky4GDqynEDzqjDAA3D3i2BAADH6tEDmy4DBynEAa3D3i2BAAB6zEAADi6jDDxynEAADi6jDDxyyGDaqjDBqhHABitB") (by decide +kernel)

theorem all9checked : ∀ z ∈ ranked, works z := allBatch (joinBatch (joinBatch (joinBatch (joinBatch (joinBatch (joinBatch (joinBatch (joinBatch r0 r1) (joinBatch r2 (joinBatch r3 r4))) (joinBatch (joinBatch r5 r6) (joinBatch r7 (joinBatch r8 r9)))) (joinBatch (joinBatch (joinBatch r10 r11) (joinBatch r12 (joinBatch r13 r14))) (joinBatch (joinBatch r15 (joinBatch r16 r17)) (joinBatch r18 (joinBatch r19 r20))))) (joinBatch (joinBatch (joinBatch (joinBatch r21 r22) (joinBatch r23 (joinBatch r24 r25))) (joinBatch (joinBatch r26 r27) (joinBatch r28 (joinBatch r29 r30)))) (joinBatch (joinBatch (joinBatch r31 r32) (joinBatch r33 (joinBatch r34 r35))) (joinBatch (joinBatch r36 (joinBatch r37 r38)) (joinBatch r39 (joinBatch r40 r41)))))) (joinBatch (joinBatch (joinBatch (joinBatch (joinBatch r42 r43) (joinBatch r44 (joinBatch r45 r46))) (joinBatch (joinBatch r47 r48) (joinBatch r49 (joinBatch r50 r51)))) (joinBatch (joinBatch (joinBatch r52 r53) (joinBatch r54 (joinBatch r55 r56))) (joinBatch (joinBatch r57 (joinBatch r58 r59)) (joinBatch r60 (joinBatch r61 r62))))) (joinBatch (joinBatch (joinBatch (joinBatch r63 r64) (joinBatch r65 (joinBatch r66 r67))) (joinBatch (joinBatch r68 (joinBatch r69 r70)) (joinBatch r71 (joinBatch r72 r73)))) (joinBatch (joinBatch (joinBatch r74 r75) (joinBatch r76 (joinBatch r77 r78))) (joinBatch (joinBatch r79 (joinBatch r80 r81)) (joinBatch r82 (joinBatch r83 r84))))))) (joinBatch (joinBatch (joinBatch (joinBatch (joinBatch (joinBatch r85 r86) (joinBatch r87 (joinBatch r88 r89))) (joinBatch (joinBatch r90 r91) (joinBatch r92 (joinBatch r93 r94)))) (joinBatch (joinBatch (joinBatch r95 r96) (joinBatch r97 (joinBatch r98 r99))) (joinBatch (joinBatch r100 (joinBatch r101 r102)) (joinBatch r103 (joinBatch r104 r105))))) (joinBatch (joinBatch (joinBatch (joinBatch r106 r107) (joinBatch r108 (joinBatch r109 r110))) (joinBatch (joinBatch r111 (joinBatch r112 r113)) (joinBatch r114 (joinBatch r115 r116)))) (joinBatch (joinBatch (joinBatch r117 r118) (joinBatch r119 (joinBatch r120 r121))) (joinBatch (joinBatch r122 (joinBatch r123 r124)) (joinBatch r125 (joinBatch r126 r127)))))) (joinBatch (joinBatch (joinBatch (joinBatch (joinBatch r128 r129) (joinBatch r130 (joinBatch r131 r132))) (joinBatch (joinBatch r133 r134) (joinBatch r135 (joinBatch r136 r137)))) (joinBatch (joinBatch (joinBatch r138 r139) (joinBatch r140 (joinBatch r141 r142))) (joinBatch (joinBatch r143 (joinBatch r144 r145)) (joinBatch r146 (joinBatch r147 r148))))) (joinBatch (joinBatch (joinBatch (joinBatch r149 r150) (joinBatch r151 (joinBatch r152 r153))) (joinBatch (joinBatch r154 (joinBatch r155 r156)) (joinBatch r157 (joinBatch r158 r159)))) (joinBatch (joinBatch (joinBatch r160 r161) (joinBatch r162 (joinBatch r163 r164))) (joinBatch (joinBatch r165 (joinBatch r166 r167)) (joinBatch r168 (joinBatch r169 r170)))))))) (joinBatch (joinBatch (joinBatch (joinBatch (joinBatch (joinBatch (joinBatch r171 r172) (joinBatch r173 (joinBatch r174 r175))) (joinBatch (joinBatch r176 r177) (joinBatch r178 (joinBatch r179 r180)))) (joinBatch (joinBatch (joinBatch r181 r182) (joinBatch r183 (joinBatch r184 r185))) (joinBatch (joinBatch r186 (joinBatch r187 r188)) (joinBatch r189 (joinBatch r190 r191))))) (joinBatch (joinBatch (joinBatch (joinBatch r192 r193) (joinBatch r194 (joinBatch r195 r196))) (joinBatch (joinBatch r197 (joinBatch r198 r199)) (joinBatch r200 (joinBatch r201 r202)))) (joinBatch (joinBatch (joinBatch r203 r204) (joinBatch r205 (joinBatch r206 r207))) (joinBatch (joinBatch r208 (joinBatch r209 r210)) (joinBatch r211 (joinBatch r212 r213)))))) (joinBatch (joinBatch (joinBatch (joinBatch (joinBatch r214 r215) (joinBatch r216 (joinBatch r217 r218))) (joinBatch (joinBatch r219 r220) (joinBatch r221 (joinBatch r222 r223)))) (joinBatch (joinBatch (joinBatch r224 r225) (joinBatch r226 (joinBatch r227 r228))) (joinBatch (joinBatch r229 (joinBatch r230 r231)) (joinBatch r232 (joinBatch r233 r234))))) (joinBatch (joinBatch (joinBatch (joinBatch r235 r236) (joinBatch r237 (joinBatch r238 r239))) (joinBatch (joinBatch r240 (joinBatch r241 r242)) (joinBatch r243 (joinBatch r244 r245)))) (joinBatch (joinBatch (joinBatch r246 r247) (joinBatch r248 (joinBatch r249 r250))) (joinBatch (joinBatch r251 (joinBatch r252 r253)) (joinBatch r254 (joinBatch r255 r256))))))) (joinBatch (joinBatch (joinBatch (joinBatch (joinBatch (joinBatch r257 r258) (joinBatch r259 (joinBatch r260 r261))) (joinBatch (joinBatch r262 r263) (joinBatch r264 (joinBatch r265 r266)))) (joinBatch (joinBatch (joinBatch r267 r268) (joinBatch r269 (joinBatch r270 r271))) (joinBatch (joinBatch r272 (joinBatch r273 r274)) (joinBatch r275 (joinBatch r276 r277))))) (joinBatch (joinBatch (joinBatch (joinBatch r278 r279) (joinBatch r280 (joinBatch r281 r282))) (joinBatch (joinBatch r283 (joinBatch r284 r285)) (joinBatch r286 (joinBatch r287 r288)))) (joinBatch (joinBatch (joinBatch r289 r290) (joinBatch r291 (joinBatch r292 r293))) (joinBatch (joinBatch r294 (joinBatch r295 r296)) (joinBatch r297 (joinBatch r298 r299)))))) (joinBatch (joinBatch (joinBatch (joinBatch (joinBatch r300 r301) (joinBatch r302 (joinBatch r303 r304))) (joinBatch (joinBatch r305 r306) (joinBatch r307 (joinBatch r308 r309)))) (joinBatch (joinBatch (joinBatch r310 r311) (joinBatch r312 (joinBatch r313 r314))) (joinBatch (joinBatch r315 (joinBatch r316 r317)) (joinBatch r318 (joinBatch r319 r320))))) (joinBatch (joinBatch (joinBatch (joinBatch r321 r322) (joinBatch r323 (joinBatch r324 r325))) (joinBatch (joinBatch r326 (joinBatch r327 r328)) (joinBatch r329 (joinBatch r330 r331)))) (joinBatch (joinBatch (joinBatch r332 r333) (joinBatch r334 (joinBatch r335 r336))) (joinBatch (joinBatch r337 (joinBatch r338 r339)) (joinBatch r340 (joinBatch r341 r342)))))))))
end Ququart.Coverage
#print axioms Ququart.Coverage.all9checked

/- Final -/

/-! End-to-end disproof for arbitrary finite inputs and outputs, mixed states
and general positive operator valued measurements, with a promise set. -/
namespace Ququart
open Local Coverage Matrix ComplexConjugate
open scoped ComplexOrder

theorem all_pairs : Pairing :=
  rule_pairing heightOf (descent_rule all9checked)

theorem simulation : Simulation := pairing_iff_simulation.mp all_pairs

theorem no_advantage : ¬ advantage := no_advantage_of_simulation simulation

theorem universal_pairing {L R : Type} [Fintype L] [Fintype R]
    (a : L → D → ℂ) (b : R → D → ℂ)
    (ha : ∀ i j, ∑ k, a k i * conj (a k j) = (1 : Mat) i j)
    (hb : ∀ i j, ∑ k, b k i * conj (b k j) = (1 : Mat) i j) :
    ∃ (s : D → L) (t : D → R), ∀ (sel : D → Bool) (h : D → ℂ),
      (∀ i, evalRow h (if sel i then b (t i) else a (s i)) = 0) → h = 0 :=
  independent_labels all_pairs a b ha hb

theorem simulate_fin2 {X B : Type} [Fintype B]
    (P : X → Fin 2 → Prop) (A : X → Fin 2 → B → Prop)
    (ρ : X → Mat) (M : B → Fin 2 → Mat)
    (hρ : ∀ x, psdReal (ρ x) ∧ trace (ρ x) = 1)
    (hm : ∀ b y, psdReal (M b y)) (hs : ∀ y, ∑ b, M b y = 1)
    (hw : ∀ x y b, P x y → ¬ A x y b → trace (ρ x * M b y) = 0) :
    ∃ (enc : X → D) (dec : D → Fin 2 → B), ∀ x y, P x y → A x y (dec (enc x) y) :=
  two_settings all_pairs P A ρ M hρ hm hs hw

/-- Choose the decoder from the two POVMs alone. It works simultaneously
for every density matrix, including mixed states. -/
theorem uniform_decoder {B : Type} [Fintype B] (M : Bool → B → Mat)
    (hm : ∀ y b, (M y b).PosSemidef) (hs : ∀ y, ∑ b, M y b = 1) :
    ∃ dec : D → Bool → B, ∀ ρ : Mat, ρ.PosSemidef → trace ρ = 1 →
      ∃ i : D, ∀ y, trace (ρ * M y (dec i y)) ≠ 0 := by
  let X := {ρ : Mat // ρ.PosSemidef ∧ trace ρ = 1}
  obtain ⟨enc,dec,ok⟩ := classical_of_pairing all_pairs
    (fun (_ : X) _ => True) (fun x y b => trace (x.val * M y b) ≠ 0)
    (fun x => x.val) M (fun x => x.property.1) (fun x => x.property.2) hm hs
    (fun _ _ _ _ h => not_not.mp h)
  exact ⟨dec,fun ρ h t => ⟨enc ⟨ρ,h,t⟩,fun y => ok ⟨ρ,h,t⟩ y trivial⟩⟩

end Ququart

#print axioms Ququart.no_advantage
#print axioms Ququart.universal_pairing
#print axioms Ququart.uniform_decoder

/- Direct negative answer to the proposed statement for Left to Solve.
The proposition below is the full negation of the existence question.
Earlier mathematical answer: Yi Yu, https://doi.org/10.5281/zenodo.25110949
Formalization and independent argument: Liuning Peng,
https://doi.org/10.5281/zenodo.25140599. -/
namespace OMA.Physics.two_input_perfect_ququart_advantage

open scoped ComplexOrder

theorem disproof : ¬ (
  ∃ (X B : Type) (_ : Fintype X) (_ : Nonempty X) (_ : Fintype B) (_ : Nonempty B)
      (P : X → Bool → Prop) (A : X → Bool → B → Prop),
    (∀ x y, P x y → ∃ b, A x y b) ∧
    (∃ (ρ : X → Matrix (Fin 4) (Fin 4) ℂ) (M : Bool → B → Matrix (Fin 4) (Fin 4) ℂ),
      (∀ x, (ρ x).PosSemidef ∧ Matrix.trace (ρ x) = 1) ∧
      (∀ y b, (M y b).PosSemidef) ∧ (∀ y, ∑ b, M y b = 1) ∧
      (∀ x y b, P x y → ¬ A x y b → Matrix.trace (ρ x * M y b) = 0)) ∧
    ¬ ∃ (f : X → Fin 4) (g : Fin 4 → Bool → B), ∀ x y, P x y → A x y (g (f x) y)) :=
  Ququart.no_advantage

end OMA.Physics.two_input_perfect_ququart_advantage

#print axioms OMA.Physics.two_input_perfect_ququart_advantage.disproof
