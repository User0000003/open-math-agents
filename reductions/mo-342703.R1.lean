import OMAStatements.S_mo_342703

-- Reduction mo-342703.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_342703_R1

open OMA.S_mo_342703

def H1 : Prop := #(ℝ →+ ℝ) = 𝔠 ^ 𝔠

def H2 : Prop := 𝔠 ^ 𝔠 = #(Equiv.Perm ℝ)

def H3 : Prop := 𝔠 ^ 𝔠 = 2 ^ 𝔠

def H4 : Prop := #{f : ℝ →+ ℝ // Continuous f} = 𝔠

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_342703.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_342703_R1
