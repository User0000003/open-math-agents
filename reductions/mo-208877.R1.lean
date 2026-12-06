import OMAStatements.S_mo_208877

-- Reduction mo-208877.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_208877_R1

open OMA.S_mo_208877

def H1 : Prop := ∀ n : ℕ, 0 < n →
      (∀ t t' : Fin n, ∑ s : Fin n, ω n ^ ((t : ℕ) * (s : ℕ)) *
          (starRingEnd ℂ) (ω n ^ ((t' : ℕ) * (s : ℕ))) = if t = t' then (n : ℂ) else 0)

def H2 : Prop := ∀ n : ℕ, (∀ x : Fin n → ℂ, ∃ s : Fin n, Real.sqrt (∑ t, ‖x t‖ ^ 2) ≤ ‖dft n x s‖)

def H3 : Prop := ∀ n : ℕ, (∀ x : Fin n → ℂ, (∀ t, x t = 1 ∨ x t = -1) →
        ∃ s : Fin n, Real.sqrt n ≤ ‖dft n x s‖)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_208877.main := by
  intro h1 h2 h3
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3⟩

end OMA.R_mo_208877_R1
