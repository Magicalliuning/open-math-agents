import Extension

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
#print axioms Ququart.Coverage.ranked_eq
#print axioms Ququart.Coverage.row_sound
