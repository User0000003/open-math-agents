import OMAStatements.S_mo_238894

-- Reduction mo-238894.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_238894_R1

open OMA.S_mo_238894

def H1 : Prop := ∀ (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1), (∀ i j, 0 ≤ transition p i j)

def H2 : Prop := ∀ (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1), (∀ i, ∑ j, transition p i j = 1)

def H3 : Prop := ∀ (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1), (∀ j, ∑ i, (1/2 : ℝ) * transition p i j = 1/2)

def H4 : Prop := ∀ (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1), (∑ i : Fin 2, ∑ j : Fin 2,
      (1/2 : ℝ) * transition p i j * Real.log (transition p i j)) =
      (1-p) * Real.log (1-p) + p * Real.log p

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_238894.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_238894_R1
