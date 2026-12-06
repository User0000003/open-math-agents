import OMAStatements.S_mo_216280

-- Reduction mo-216280.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_216280_R1

open OMA.S_mo_216280

def H1 : Prop := (FootIn (1, 0) (0, 1) ∧ FootIn (0, 1) (-1, -1) ∧ FootIn (-1, -1) (1, 0))

def H2 : Prop := ¬ FootIn (1, 2) (0, 1)

def H3 : Prop := ((!![1, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ).det = 1 ∧
      (!![0, 1; -1, -1] : Matrix (Fin 2) (Fin 2) ℤ).det = 1 ∧
      (!![-1, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℤ).det = 1)

def H4 : Prop := ((!![1, 2; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ).det = 1 ∧
      (!![0, 1; -1, -3] : Matrix (Fin 2) (Fin 2) ℤ).det = 1 ∧
      (!![-1, -3; 1, 2] : Matrix (Fin 2) (Fin 2) ℤ).det = 1)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_216280.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_216280_R1
