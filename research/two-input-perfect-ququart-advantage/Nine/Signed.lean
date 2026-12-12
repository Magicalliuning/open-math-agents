import Identities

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
#print axioms Ququart.Algebra.Old.sound
#print axioms Ququart.Algebra.Extra.sound
#print axioms Ququart.Algebra.Impossible.sound
