import OMAStatements.S_mo_116074

-- Reduction mo-116074.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_116074_R1

open OMA.S_mo_116074

def H1 : Prop := ∀ n : ℕ, 1 < n →
    (∀ t : ℝ, rot n t ^ n = exp (t * I))

def H2 : Prop := ∀ n : ℕ, ∀ z w : ℂ, normSq z + normSq w = 1 → ∀ c : ℝ,
      ((c : ℂ) * hopf z w (deriv (fun t => rot n t * z) 0)
        (deriv (fun t => rot n t * w) 0) = I ↔ c = n)

theorem main : H1 → H2 → type_of% @OMA.S_mo_116074.main := by
  intro h1 h2
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2⟩

end OMA.R_mo_116074_R1
