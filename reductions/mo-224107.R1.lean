import OMAStatements.S_mo_224107

-- Reduction mo-224107.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_224107_R1

open OMA.S_mo_224107

def H1 : Prop := IsLink 3 (fun i => ([false, true, false, true, true, true, false, false] : List Bool).getD i false)

def H2 : Prop := IsLink 3 (fun i => ([false, true, true, true, false, true, false, false] : List Bool).getD i false)

def H3 : Prop := Fintype.card {w : Fin (2 ^ 1) → Bool // IsLink 1 w} = 1

def H4 : Prop := Fintype.card {w : Fin (2 ^ 2) → Bool // IsLink 2 w} = 1 ∧ Fintype.card {w : Fin (2 ^ 3) → Bool // IsLink 3 w} = 2

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_224107.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_224107_R1
