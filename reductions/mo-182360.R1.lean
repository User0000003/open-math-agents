import OMAStatements.S_mo_182360

-- Reduction mo-182360.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_182360_R1

open OMA.S_mo_182360

def H1 : Prop := ∀ a b c d k : ℝ, 0 < k → a^2+b^2+c^2+d^2 = 1 →
    (a*(-b)+b*a+c*(-k*d)+d*(k*c) = 0)

def H2 : Prop := ∀ a b c d k : ℝ, (-b ≠ 0 ∨ a ≠ 0 ∨ -k*d ≠ 0 ∨ k*c ≠ 0)

def H3 : Prop := ∀ a b c d k : ℝ, ∀ t : ℝ,
      (a*Real.cos t-b*Real.sin t)^2 + (a*Real.sin t+b*Real.cos t)^2 = a^2+b^2

def H4 : Prop := ∀ a b c d k : ℝ, (c*Real.cos (k*t)-d*Real.sin (k*t))^2 + (c*Real.sin (k*t)+d*Real.cos (k*t))^2 = c^2+d^2

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_182360.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_182360_R1
