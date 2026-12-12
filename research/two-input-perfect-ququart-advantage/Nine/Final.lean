import Checked9
import Descent
import Game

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
#print axioms Ququart.all_pairs
#print axioms Ququart.simulation
#print axioms Ququart.no_advantage
#print axioms Ququart.universal_pairing
#print axioms Ququart.simulate_fin2
#print axioms Ququart.uniform_decoder
