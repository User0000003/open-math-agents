import OMAStatements.S_mo_311336

-- Reduction mo-311336.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_311336_R1

open OMA.S_mo_311336

def H1 : Prop := ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)], p ≠ ⊤ →
    IsGδ ((B p)ᶜ)

def H2 : Prop := ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)], ¬ IsGδ (B p)

def H3 : Prop := ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)], IsGδ (A p \ B p)

def H4 : Prop := ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)], ¬ IsGδ ((A p \ B p)ᶜ)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_311336.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_311336_R1
