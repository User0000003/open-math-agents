import OMAStatements.S_mo_260169

-- Reduction mo-260169.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_260169_R1

open OMA.S_mo_260169

def H1 : Prop := (∑ i, f i) = 0

def H2 : Prop := (∑ i, g i) = 0

def H3 : Prop := (∑ i, f i * g i) = 0

def H4 : Prop := (∑ i, (f i)^2) = 1 ∧ (∑ i, (g i)^2) = 1 ∧ (∑ i, ∑ j, min ((f i-f j)^2) ((g i-g j)^2)) /
      (∑ i, ∑ j, max ((f i-f j)^2) ((g i-g j)^2)) = 1/3 ∧ (1:ℚ)/7 ≤ 1/3

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_260169.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_260169_R1
