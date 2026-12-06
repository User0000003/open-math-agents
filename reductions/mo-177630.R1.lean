import OMAStatements.S_mo_177630

-- Reduction mo-177630.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_177630_R1

open OMA.S_mo_177630

def H1 : Prop := (∀ x y : HF, adj (adj x y) y = adj x y)

def H2 : Prop := (∀ x y z : HF, adj (adj x y) z = adj (adj x z) y)

def H3 : Prop := (∀ x y z : HF, adj (adj x y) z = adj x y → adj x z = x ∨ z = y)

def H4 : Prop := (∀ x : HF, adj zero x ≠ x)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_177630.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_177630_R1
