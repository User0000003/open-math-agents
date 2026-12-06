import OMAStatements.S_mo_311890

-- Reduction mo-311890.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_311890_R1

open OMA.S_mo_311890

def H1 : Prop := ContDiff ℝ 2 Q

def H2 : Prop := (∀ x, deriv (deriv Q) x + 2 * Q x ^ 3 - Q x = 0)

def H3 : Prop := deriv Q 0 = 0

def H4 : Prop := (∀ x, 0 < Q x) ∧ Tendsto Q atTop (𝓝 0)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_311890.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_311890_R1
