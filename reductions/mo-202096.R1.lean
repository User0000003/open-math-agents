import OMAStatements.S_mo_202096

-- Reduction mo-202096.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_202096_R1

open OMA.S_mo_202096

def H1 : Prop := (∀ s : Fin 3 → Bool, (matrix s).det = 0 ∧ ∀ i, matrix s i i = 1)

def H2 : Prop := (∀ s : Fin 3 → Bool, ∀ i j, i ≠ j → -1 < matrix s i j ∧ matrix s i j < 1)

def H3 : Prop := (∀ i j : Fin 3, i ≠ j → ∑ s : Fin 3 → Bool, matrix s i j = 0)

def H4 : Prop := (∀ i j k l : Fin 3, i ≠ j → k ≠ l →
      ¬ (i = k ∧ j = l) → ¬ (i = l ∧ j = k) → ∀ u v : Bool,
      (Finset.univ.filter (fun s : Fin 3 → Bool =>
        decide (s i = s j) = u ∧ decide (s k = s l) = v)).card = 2)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_202096.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_202096_R1
