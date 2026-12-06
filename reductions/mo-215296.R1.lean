import OMAStatements.S_mo_215296

-- Reduction mo-215296.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_215296_R1

open OMA.S_mo_215296

def H1 : Prop := ∀ r : ℝ, 0 < r → r < 1 →
    (∀ x y : ℝ, x ≠ 0 ∨ y ≠ 0 → 0 < x^2 + 2*r*x*y + y^2)

def H2 : Prop := ∀ r : ℝ, (∀ x y : ℝ, x ≠ 0 ∨ y ≠ 0 → 0 < x^2 - 2*r*x*y + y^2)

def H3 : Prop := ∀ r : ℝ, R r ≠ R (-r)

def H4 : Prop := ∀ r : ℝ, D r = D (-r)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_215296.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_215296_R1
