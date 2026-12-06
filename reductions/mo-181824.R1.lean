import OMAStatements.S_mo_181824

-- Reduction mo-181824.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_181824_R1

open OMA.S_mo_181824

def H1 : Prop := ∀ (a b : EuclideanSpace ℝ (Fin 3)), a ≠ b →
  (∀ x, (inner ℝ a x > inner ℝ b x ↔ 0 < inner ℝ (a-b) x))

def H2 : Prop := ∀ (a b : EuclideanSpace ℝ (Fin 3)), (∃ x, ‖x‖ = 1 ∧ inner ℝ a x > inner ℝ b x)

def H3 : Prop := ∀ (a b : EuclideanSpace ℝ (Fin 3)), (∃ x, ‖x‖ = 1 ∧ inner ℝ a x < inner ℝ b x)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_181824.main := by
  intro h1 h2 h3
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3⟩

end OMA.R_mo_181824_R1
