import OMAStatements.S_mo_302098

-- Reduction mo-302098.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_302098_R1

open OMA.S_mo_302098

def H1 : Prop := (∀ m ∈ Finset.Icc 1 3, m ∈ [1, 2, 1, 3, 1, 2])

def H2 : Prop := (∀ x ∈ [1, 2, 1, 3, 1, 2], x ∈ Finset.Icc 1 3)

def H3 : Prop := complexity 3 [1, 2, 1, 3, 1, 2] = 3

def H4 : Prop := c [1, 2, 1, 3, 1, 2] 1 2 = 3

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_302098.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_302098_R1
