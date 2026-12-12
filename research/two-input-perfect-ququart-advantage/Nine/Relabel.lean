import Support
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
#print axioms Ququart.Coverage.coverage_transfer

