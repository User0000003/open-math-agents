import OMAStatements.S_mo_148780

-- Reduction mo-148780.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_148780_R1

open OMA.S_mo_148780

def H1 : Prop := (∀ x y z : ℤ, f₁ x z + f x y z = (x + y + z) ^ 4)

def H2 : Prop := (f₁ (-8) (-31) = 1876833 ∧ f (-8) 13 (-31) = -1419857 ∧ (-8 + 13 + -31 : ℤ) ^ 4 = 456976)

def H3 : Prop := (f₁ (-3) (-10) = 22000 ∧ f (-3) 26 (-10) = 6561 ∧ (-3 + 26 + -10 : ℤ) ^ 4 = 28561)

def H4 : Prop := (f₁ (-15) (-10) = 70000 ∧ f (-15) 23 (-10) = -69984 ∧ (-15 + 23 + -10 : ℤ) ^ 4 = 16)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_148780.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_148780_R1
