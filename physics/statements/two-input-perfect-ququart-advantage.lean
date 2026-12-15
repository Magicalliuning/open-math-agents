import Mathlib.Analysis.Matrix.Order

/-!
Perfect ququart advantage with two measurement settings
https://lefttosolve.com/physics/p/two-input-perfect-ququart-advantage

Formal statement by Magicalliuning with OpenAI Codex.
The question asks for existence. A negative answer proves the negation
of the entire type of main. The placeholder is for statement review.
-/

namespace OMA.Physics.two_input_perfect_ququart_advantage

open scoped ComplexOrder

/-- Bob's two inputs are the two values of Bool. P is the promise.
A x y is the winning predicate on outcomes. Only promised pairs constrain
the players. The encoding f sees x alone and the response g sees only
the message and Bob's input. The states and both POVMs may be mixed
and nonprojective, respectively. -/
theorem main :
  ∃ (X B : Type) (_ : Fintype X) (_ : Nonempty X) (_ : Fintype B) (_ : Nonempty B)
      (P : X → Bool → Prop) (A : X → Bool → B → Prop),
    (∀ x y, P x y → ∃ b, A x y b) ∧
    (∃ (ρ : X → Matrix (Fin 4) (Fin 4) ℂ) (M : Bool → B → Matrix (Fin 4) (Fin 4) ℂ),
      (∀ x, (ρ x).PosSemidef ∧ Matrix.trace (ρ x) = 1) ∧
      (∀ y b, (M y b).PosSemidef) ∧ (∀ y, ∑ b, M y b = 1) ∧
      (∀ x y b, P x y → ¬ A x y b → Matrix.trace (ρ x * M y b) = 0)) ∧
    ¬ ∃ (f : X → Fin 4) (g : Fin 4 → Bool → B), ∀ x y, P x y → A x y (g (f x) y) := by
  sorry

end OMA.Physics.two_input_perfect_ququart_advantage
