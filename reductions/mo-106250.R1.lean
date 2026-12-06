import OMAStatements.S_mo_106250

-- Reduction mo-106250.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_106250_R1

open OMA.S_mo_106250

def H1 : Prop := (∀ (S : Set ℂ), volume S ≠ 0 → volume S ≠ ∞ → ∀ (n : ℕ) (r : ℝ),
      expected (centerLaw S) n r = ∫⁻ x, 1-(1-overlap S r x)^n ∂volume)

def H2 : Prop := (∀ R r : ℝ, 0 < R → 0 < r →
      Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) *
        (π*(R+r)^2-(expected (centerLaw (closedBall 0 R)) n r).toReal))
        atTop (𝓝 (CoverageAnswer.circleCoefficient R r)))

def H3 : Prop := (∀ s r : ℝ, 0 < s → 0 < r →
      Tendsto (fun n : ℕ => (n:ℝ)^(1/2:ℝ) *
        (s^2+4*s*r+π*r^2-(expected (centerLaw (CoveragePolygon.square s)) n r).toReal))
        atTop (𝓝 (2*sqrt 2*r*s*(Gamma (3/4))^2)))

def H4 : Prop := (∀ (k : ℕ) (R r : ℝ), 3 ≤ k → 0 < R → 0 < r →
      Tendsto (fun n : ℕ => (n:ℝ)^(1/2:ℝ) *
        (CoverageRegularAnswer.polyArea k R + 2*k*R*sin (CoverageRegularPolygon.angle k)*r + π*r^2 -
          (expected (centerLaw (CoverageRegularPolygon.polygon k R)) n r).toReal))
        atTop (𝓝 (CoverageRegularAnswer.constant k R r)))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_106250.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_106250_R1
