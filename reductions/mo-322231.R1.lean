import OMAStatements.S_mo_322231

-- Reduction mo-322231.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_322231_R1

open OMA.S_mo_322231

def H1 : Prop := ∀ n : ℕ, (R25 n).Finite

def H2 : Prop := ∀ n : ℕ, (R2 n).Finite

def H3 : Prop := ∀ n : ℕ, ((n % 5 = 1 ∨ n % 5 = 4) → 2 * (R25 n).ncard = (R2 n).ncard)

def H4 : Prop := ∀ n : ℕ, ((n % 5 = 2 ∨ n % 5 = 3) → R25 n = ∅) ∧ (5 ∣ n → ¬ 25 ∣ n → R25 n = ∅) ∧ (25 ∣ n → (R25 n).ncard = (R2 (n / 25)).ncard)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_322231.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_322231_R1
