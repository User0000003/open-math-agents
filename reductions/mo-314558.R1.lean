import OMAStatements.S_mo_314558

-- Reduction mo-314558.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_314558_R1

open OMA.S_mo_314558

def H1 : Prop := (∀ v w : ℝ, max |v-w| |v+w| = |v|+|w|)

def H2 : Prop := (∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω)
      (v θ : Ω → ℝ) (m r d : ℝ), 0 < r → r ≤ π/4 → |m| ≤ r →
      (∀ᵐ t ∂μ, |θ t-m| ≤ r) → Integrable v μ → Measurable θ →
      (∫ t, v t*cos (θ t) ∂μ) = 0 → (∫ t, v t*sin (θ t) ∂μ) = d →
      d*(cos r/sin r) ≤ ∫ t, |v t| ∂μ)

def H3 : Prop := (∀ b d : ℝ, 0 < b → 0 < d →
      0 < bestHalfAngle b d ∧ bestHalfAngle b d ≤ π/4 ∧
      ∀ α : ℝ, 0 < α → α ≤ π/4 →
        sidewaysCost b d (bestHalfAngle b d) ≤ sidewaysCost b d α)

def H4 : Prop := (∀ d a : ℝ, 0 < d → 0 < a → a ≤ π/4 →
      ∃ v u : ℝ, v*cos (2*a)+u = 0 ∧ v*sin (2*a) = d ∧
        |v|+|u| = d*(cos a/sin a)) ∧ (∀ V b d T turnVar length : ℝ, 0 < b → 0 < d →
      length+b*turnVar ≤ V*T →
      ((π ≤ turnVar ∧ d ≤ length) ∨
        ∃ a : ℝ, 0 < a ∧ a ≤ π/4 ∧ 4*a ≤ turnVar ∧ d*(cos a/sin a) ≤ length) →
      sidewaysCost b d (bestHalfAngle b d) ≤ V*T)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_314558.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_314558_R1
