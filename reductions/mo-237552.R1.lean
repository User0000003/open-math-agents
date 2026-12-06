import OMAStatements.S_mo_237552

-- Reduction mo-237552.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_237552_R1

open OMA.S_mo_237552

def H1 : Prop := ∀ t : ℝ, 0 < t →
    Theta (1 / t) = Real.sqrt t * Theta t

def H2 : Prop := ∀ t : ℝ, (∑' k : ℕ, Real.exp (-Real.pi * ((k : ℝ) + 1) ^ 2 * t)) = (Theta t - 1) / 2

theorem main : H1 → H2 → type_of% @OMA.S_mo_237552.main := by
  intro h1 h2
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2⟩

end OMA.R_mo_237552_R1
