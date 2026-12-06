import OMAStatements.S_mo_176831

-- Reduction mo-176831.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_176831_R1

open OMA.S_mo_176831

def H1 : Prop := ∀ q : ℚ, q ≠ 0 →
    (¬ ∃ r : ℚ, r ^ 2 = -4 * q ^ 4)

def H2 : Prop := ∀ q : ℚ, ¬ Irreducible ((X : ℚ[X]) ^ 4 - C (-4 * q ^ 4))

theorem main : H1 → H2 → type_of% @OMA.S_mo_176831.main := by
  intro h1 h2
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2⟩

end OMA.R_mo_176831_R1
