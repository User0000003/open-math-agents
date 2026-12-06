import OMAStatements.S_mo_326691

-- Reduction mo-326691.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_326691_R1

open OMA.S_mo_326691

def H1 : Prop := List.ofFn (fun j : Fin 6 => count 6 2 j) = [1, 5, 7, 8, 8, 13]

def H2 : Prop := List.ofFn (fun j : Fin 4 => count 4 3 j) = [1, 8, 9, 14]

def H3 : Prop := List.ofFn (fun j : Fin 5 => count 5 3 j) = [1, 13, 19, 23, 29]

def H4 : Prop := List.ofFn (fun j : Fin 6 => count 6 3 j) = [1, 29, 46, 54, 55, 75]

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_326691.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_326691_R1
