import Local
import Mathlib.Tactic.FinCases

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

#print axioms Ququart.Local.transfer
#print axioms Ququart.Local.plucker
#print axioms Ququart.Algebra.step_sound
#print axioms Ququart.Algebra.check_sound
#print axioms Ququart.Algebra.reject
