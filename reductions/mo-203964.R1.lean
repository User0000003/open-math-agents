import OMAStatements.S_mo_203964

-- Reduction mo-203964.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_203964_R1

open OMA.S_mo_203964

def H1 : Prop := (∀ (ι : Type*) [Fintype ι] [DecidableEq ι] (J : Matrix ι ι ℝ),
      (feasibleGains J).Nonempty ∧
      (∀ (K : Matrix ι ι ℝ) (r : ℝ), Function.Injective K.mulVec →
        (GainBound J K r ↔ 0 ≤ r ∧ ∀ v ≠ 0, gainRatio J K v ≤ r)) ∧
      (∀ (lam : ℂ) (u : ι → ℂ), u ≠ 0 → (J.map Complex.ofReal) *ᵥ u = lam • u →
        ‖lam‖ ≤ optimumGain J) ∧
      (∀ r : ℝ, 0 ≤ r → (∀ v, energy (J *ᵥ v) ≤ r ^ 2 * energy v) → optimumGain J ≤ r) ∧
      ∀ c : ℝ, 0 < c → optimumGain (c • J) = c * optimumGain J)

def H2 : Prop := nilpotentExample * nilpotentExample = 0

def H3 : Prop := 0 < nilpotentGainLower

def H4 : Prop := nilpotentGainLower ≤ optimumGain nilpotentExample

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_203964.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_203964_R1
