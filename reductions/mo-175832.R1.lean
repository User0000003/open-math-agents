import OMAStatements.S_mo_175832

-- Reduction mo-175832.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_175832_R1

open OMA.S_mo_175832

def H1 : Prop := IsLeast (Adm 1) 1

def H2 : Prop := IsLeast (Adm 2) 4

def H3 : Prop := IsLeast (Adm 3) 11

def H4 : Prop := ∀ A : Finset ℕ, A.card = 3 → (∀ a ∈ A, 0 < a ∧ a ≤ 11) → IsB3 A →
      A = {1, 7, 11} ∨ A = {1, 8, 11} ∨ A = {3, 10, 11} ∨ A = {4, 10, 11}

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_175832.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_175832_R1
