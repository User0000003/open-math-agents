import OMAStatements.S_mo_282120

-- Reduction mo-282120.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_282120_R1

open OMA.S_mo_282120

def H1 : Prop := (∀ x y z : T, mul (mul x y) z = mul x (mul y z))

def H2 : Prop := (∀ x : T, mul unit x=x ∧ mul x unit=x ∧ mul x (inv x)=unit ∧ mul (inv x) x=unit)

def H3 : Prop := (∀ x y z : T, mul (comm x y) z=mul z (comm x y))

def H4 : Prop := (∀ x : T, mul (mul (mul x x) x) x=unit) ∧ (∃ x y : T, mul x y ≠ mul y x)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_282120.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_282120_R1
