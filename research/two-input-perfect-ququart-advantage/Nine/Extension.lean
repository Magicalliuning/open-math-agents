import Catalogue
import ExtraData
import ImpossibleData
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
#print axioms Ququart.Coverage.root_sound
#print axioms Ququart.Coverage.spans9
