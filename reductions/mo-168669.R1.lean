import OMAStatements.S_mo_168669

-- Reduction mo-168669.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_168669_R1

open OMA.S_mo_168669

def H1 : Prop := IsConnected pos

def H2 : Prop := IsConnected neg

def H3 : Prop := Disjoint pos neg

def H4 : Prop := pos ∪ neg = {p : ℝ × ℝ | p.1^2-p.2^2=1}

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_168669.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_168669_R1
