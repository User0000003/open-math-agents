import OMAStatements.S_mo_243233

-- Reduction mo-243233.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_243233_R1

open OMA.S_mo_243233

def H1 : Prop := ContinuousOn u (Set.Icc (-1) 1)

def H2 : Prop := u 1 = 0

def H3 : Prop := u (-1) = 0

def H4 : Prop := (∀ x ∈ Set.Ioo (-1 : ℝ) 1, ∀ φ : ℝ → ℝ, DifferentiableAt ℝ φ x →
        IsLocalMax (fun y => u y - φ y) x → F (u x) (deriv φ x) ≤ 0) ∧ (∀ x ∈ Set.Ioo (-1 : ℝ) 1, ∀ φ : ℝ → ℝ, DifferentiableAt ℝ φ x →
        IsLocalMin (fun y => u y - φ y) x → 0 ≤ F (u x) (deriv φ x))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_243233.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_243233_R1
