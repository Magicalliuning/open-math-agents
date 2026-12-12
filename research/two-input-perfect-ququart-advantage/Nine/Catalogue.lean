import Relabel
import Eight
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
#print axioms Ququart.Coverage.positive
#print axioms Ququart.Coverage.positive_signed
#print axioms Ququart.Coverage.old_length
