import OMAStatements.S_mo_118386

-- Reduction mo-118386.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_118386_R1

open OMA.S_mo_118386

def H1 : Prop := S 9 4 3 6 = -3889

def H2 : Prop := Nat.Prime 3889

def H3 : Prop := (∃ p : ℕ, p.Prime ∧ S 19 14 4 26 = p)

def H4 : Prop := (∃ p : ℕ, p.Prime ∧ S 19 14 4 23 = p)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_118386.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_118386_R1
