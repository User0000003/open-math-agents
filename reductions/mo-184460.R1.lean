import OMAStatements.S_mo_184460

-- Reduction mo-184460.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_184460_R1

open OMA.S_mo_184460

def H1 : Prop := ∀ μ a b : ℝ, a < b →
      dH (truncGaussian (-μ) a b) (truncGaussian μ a b) ^ 2 ≤
          dH (truncGaussian (-μ) a b) (truncGaussian μ a b)

def H2 : Prop := ∀ μ a b : ℝ, dH (truncGaussian (-μ) a b) (truncGaussian μ a b) ≤
          dTV (truncGaussian (-μ) a b) (truncGaussian μ a b)

theorem main : H1 → H2 → type_of% @OMA.S_mo_184460.main := by
  intro h1 h2
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2⟩

end OMA.R_mo_184460_R1
