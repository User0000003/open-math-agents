import OMAStatements.S_mo_143924

-- Reduction mo-143924.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_143924_R1

open OMA.S_mo_143924

def H1 : Prop := (∀ z w, diagonal (hmul z w) =
      ((diagonal z).1 * (diagonal w).1, (diagonal z).2 * (diagonal w).2))

def H2 : Prop := (Function.LeftInverse undiagonal diagonal ∧ Function.RightInverse undiagonal diagonal)

def H3 : Prop := ∀ (U : Set (ℝ × ℝ)), IsOpen U →
    ∀ (u v : (ℝ × ℝ) → ℝ)
      (Du Dv : (ℝ × ℝ) → (ℝ × ℝ) →L[ℝ] ℝ),
      (∀ p ∈ U, HasFDerivAt u (Du p) p) →
      (∀ p ∈ U, HasFDerivAt v (Dv p) p) →
      ((∀ p ∈ U, PDE u v Du Dv p) ↔ (∀ p ∈ U, HyperbolicODE u v Du Dv p))

def H4 : Prop := ((∀ p ∈ U, PDE u v Du Dv p) ↔ (∀ p ∈ U, Decoupled u v Du Dv p))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_143924.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_143924_R1
