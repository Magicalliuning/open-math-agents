import Verify9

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
#print axioms Ququart.Coverage.pivot_equiv
#print axioms Ququart.Coverage.descent_rule
