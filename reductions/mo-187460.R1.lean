import OMAStatements.S_mo_187460

-- Reduction mo-187460.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_187460_R1

open OMA.S_mo_187460

def H1 : Prop := ∀ L C : ℝ, 0 < L →
  (0-L/2)+(L-L/2)=0

def H2 : Prop := ∀ L C : ℝ, ((0-L/2)^2+(L-L/2)^2 ≤ C * (∫ x in (0:ℝ)..L, (1:ℝ)^2) → L/2 ≤ C)

theorem main : H1 → H2 → type_of% @OMA.S_mo_187460.main := by
  intro h1 h2
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2⟩

end OMA.R_mo_187460_R1
