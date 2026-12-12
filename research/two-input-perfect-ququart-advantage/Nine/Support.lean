import Identities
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
#print axioms Ququart.Coverage.certify8

