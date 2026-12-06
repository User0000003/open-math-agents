import OMAStatements.S_mo_235697

-- Reduction mo-235697.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_235697_R1

open OMA.S_mo_235697

def H1 : Prop := |(-10 : ℝ) - 0| < |11 - 0|

def H2 : Prop := |(10 : ℝ) - 0| < |11 - 0|

def H3 : Prop := (∀ c r : ℝ, |(-10 : ℝ) - c| ≤ r → |(10 : ℝ) - c| ≤ r → 10 ≤ r)

def H4 : Prop := |(0 : ℝ) - 11 / 2| ≤ 11 / 2 ∧ |(11 : ℝ) - 11 / 2| ≤ 11 / 2 ∧ |(10 : ℝ) - 11 / 2| ≤ 11 / 2 ∧ (11 / 2 : ℝ) < 10

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_235697.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_235697_R1
