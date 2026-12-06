import OMAStatements.S_mo_124509

-- Reduction mo-124509.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_124509_R1

open OMA.S_mo_124509

def H1 : Prop := (∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (A : Ω → ℝ), AEMeasurable A μ → (∀ᵐ ω ∂μ, A ω ∈ Set.Icc 0 (1 / 2)) →
      Admissible (fun _ => ∫ ω, A ω ∂μ) (fun _ => ∫ ω, A ω ^ 2 ∂μ))

def H2 : Prop := (∀ p q : ℕ → ℝ, Admissible p q → Summable (goodMass p q) ∧ success p q < 1)

def H3 : Prop := (∀ a : ℝ, 0 ≤ a → a ≤ 1 / 2 → Admissible (fun _ => a) (fun _ => a ^ 2))

def H4 : Prop := (∀ a : ℝ, 0 < a → a ≤ 1 / 2 → stationarySuccess a = 1 / (1 + a)) ∧ (∀ ε : ℝ, 0 < ε → ∃ a : ℝ, 0 < a ∧ a ≤ 1 / 2 ∧ 1 - ε < stationarySuccess a) ∧ IsLUB {s : ℝ | ∃ p q : ℕ → ℝ, Admissible p q ∧ success p q = s} 1 ∧ stationarySuccess 0 = 0 ∧ (∀ a : ℝ, bellmanAtOptimum a ≤ 1 ∧ (bellmanAtOptimum a = 1 ↔ a = 0))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_124509.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_124509_R1
