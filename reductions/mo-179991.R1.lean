import OMAStatements.S_mo_179991

-- Reduction mo-179991.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_179991_R1

open OMA.S_mo_179991

def H1 : Prop := ∀ q : ℝ, q ≠ 1 →
    (∀ p r : ℝ, 0 < p → 0 < r →
      qInformation q (p * r) = qInformation q p + qInformation q r +
        (1 - q) * qInformation q p * qInformation q r)

def H2 : Prop := ∀ q : ℝ, (∀ x : ℝ, 0 < x → x < 1 →
      tsallis q x = x * qInformation q x + (1 - x) * qInformation q (1 - x))

def H3 : Prop := ∀ q : ℝ, (∀ x y : ℝ, 0 ≤ x → x < 1 → 0 ≤ y → y < 1 → x + y ≤ 1 →
      (0 < q ∨ (0 < x ∧ 0 < y ∧ x + y < 1)) →
      (tsallis q x + (1 - x) ^ q * tsallis q (y / (1 - x)) =
        tsallis q y + (1 - y) ^ q * tsallis q (x / (1 - y))) ∧
      (Real.exp ((1 - q) * renyi q x) +
        (1 - x) ^ q * (Real.exp ((1 - q) * renyi q (y / (1 - x))) - 1) =
       Real.exp ((1 - q) * renyi q y) +
        (1 - y) ^ q * (Real.exp ((1 - q) * renyi q (x / (1 - y))) - 1)))

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_179991.main := by
  intro h1 h2 h3
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3⟩

end OMA.R_mo_179991_R1
