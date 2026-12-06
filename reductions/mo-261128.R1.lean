import OMAStatements.S_mo_261128

-- Reduction mo-261128.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_261128_R1

open OMA.S_mo_261128

def H1 : Prop := Function.Injective (![2, 3, 4] : Fin 3 → Fin 6)

def H2 : Prop := Function.Injective (![3, 4, 5] : Fin 3 → Fin 6)

def H3 : Prop := IsTri (M.submatrix (![2, 3, 4] : Fin 3 → Fin 6) (![3, 4, 5] : Fin 3 → Fin 6))

def H4 : Prop := Function.Injective (![1, 2, 5, 3] : Fin 4 → Fin 6) ∧ Function.Injective (![3, 1, 0, 4] : Fin 4 → Fin 6) ∧ IsTri (M.submatrix (![1, 2, 5, 3] : Fin 4 → Fin 6) (![3, 1, 0, 4] : Fin 4 → Fin 6))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_261128.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_261128_R1
