import OMAStatements.S_mo_297486

-- Reduction mo-297486.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_297486_R1

open OMA.S_mo_297486

def H1 : Prop := (Finset.univ.filter (fun M : Fin 2 → Fin 2 → ZMod 2 =>
      (∀ i, M i i = 1) ∧ ∀ i j, j < i → M i j = 0)).card = 2 ^ (2 * (2 - 1) / 2)

def H2 : Prop := (Finset.univ.filter (fun M : Fin 3 → Fin 3 → ZMod 2 =>
      (∀ i, M i i = 1) ∧ ∀ i j, j < i → M i j = 0)).card = 2 ^ (3 * (3 - 1) / 2)

def H3 : Prop := (Finset.univ.filter (fun M : Fin 2 → Fin 2 → ZMod 3 =>
      (∀ i, M i i = 1) ∧ ∀ i j, j < i → M i j = 0)).card = 3 ^ (2 * (2 - 1) / 2)

def H4 : Prop := (Finset.univ.filter (fun M : Fin 3 → Fin 3 → ZMod 3 =>
      (∀ i, M i i = 1) ∧ ∀ i j, j < i → M i j = 0)).card = 3 ^ (3 * (3 - 1) / 2)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_297486.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_297486_R1
