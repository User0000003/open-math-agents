import OMAStatements.S_oeis_a257470

-- Reduction oeis-a257470.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_oeis_a257470_R1

open OMA.S_oeis_a257470

def H1 : Prop := -- (i)
    (∀ k, 0 < k → a (3 * k + 2) = a (3 * k - 1) + 2 ∨ a (3 * k + 2) = a (3 * k - 1) + 1)

def H2 : Prop := -- (ii)
    (S.Infinite ∧ ∀ k, 0 < k → D (2 * k) = 1)

def H3 : Prop := -- (iii)
    ((∀ k, 0 < k → E k = 4 ∨ E k = 8) ∧ E 1 = 4 ∧ E 2 ≠ 4 ∧ InPairs E 4 2)

def H4 : Prop := -- (iv)
    ({k | RunStart k}.Infinite ∧ R 1 = 6 ∧ R 2 = 3 ∧ (∀ j, 3 ≤ j → R j = 3 ∨ R j = 7) ∧
      InPairs R 3 3 ∧ ∀ j, ∃ j', j < j' ∧ R j' = 3)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a257470.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_oeis_a257470_R1
