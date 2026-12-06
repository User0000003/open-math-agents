import OMAStatements.S_mo_294378

-- Reduction mo-294378.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_294378_R1

open OMA.S_mo_294378

def H1 : Prop := ∀ a b : ℂ, ((∃ s t : ℂ, s ≠ 0 ∧ t ≠ 0 ∧ 6*t^2/s = a ∧ s*t^3 = b) ↔ a ≠ 0 ∧ b ≠ 0)

def H2 : Prop := ∀ a b : ℂ, ∀ (x₀ : ℂ) (m : ℕ) (c : ℕ → ℂ), PoleSolution a b x₀ m c →
      m = 2

def H3 : Prop := ∀ a b : ℂ, a * c 0 = 6

def H4 : Prop := ∀ a b : ℂ, c 1 = 0 ∧ (c 0 = 1 ↔ a = 6)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_294378.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_294378_R1
