import OMAStatements.S_mo_219194

-- Reduction mo-219194.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_219194_R1

open OMA.S_mo_219194

def H1 : Prop := (Finset.univ.filter (fun i : Fin 5 => (∑ j : Fin 10, H i j) = 4)).card = 2

def H2 : Prop := (Finset.univ.filter (fun i : Fin 5 => (∑ j : Fin 10, H i j) = 5)).card = 3

def H3 : Prop := (Finset.univ.filter (fun j : Fin 10 => (∑ i : Fin 5, H i j) = 2)).card = 7

def H4 : Prop := (Finset.univ.filter (fun j : Fin 10 => (∑ i : Fin 5, H i j) = 3)).card = 3 ∧ (Finset.univ.filter (fun p : Fin 10 × Fin 10 => p.1 < p.2 ∧
      1 < ∑ i : Fin 5, H i p.1 * H i p.2)).card = 8

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_219194.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_219194_R1
