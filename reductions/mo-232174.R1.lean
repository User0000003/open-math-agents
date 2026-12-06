import OMAStatements.S_mo_232174

-- Reduction mo-232174.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_232174_R1

open OMA.S_mo_232174

def H1 : Prop := Function.Bijective coord

def H2 : Prop := (∀ v, pairing v = (coord v).1 - (coord v).2)

def H3 : Prop := (layer 0).image coord = {(1,-1),(-1,1)}

def H4 : Prop := layer 1 = {(0,1),(1,1),(2,1),(3,1),(-3,-2)} ∧ (∀ j : Fin 4, coord (j,1) = ((j:ℤ)-1,2-(j:ℤ))) ∧ coord (-3,-2) = (-1,-1) ∧ (∀ j : Fin 4, ∀ i : ℕ, dualCoeff (j,1) 1 i = Nat.choose j i ∧ dualCoeff (j,1) (-1) i = Nat.choose (3-j.val) i) ∧ (∀ i : ℕ, 0 < i → dualCoeff (-3,-2) 1 i = 0 ∧ dualCoeff (-3,-2) (-1) i = 0)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_232174.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_232174_R1
