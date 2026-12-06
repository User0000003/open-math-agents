import OMAStatements.S_mo_282904

-- Reduction mo-282904.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_282904_R1

open OMA.S_mo_282904

def H1 : Prop := ∀ a b c d : ℕ, 0 < a → 0 < b → 0 < c → a ^ 3 + b ^ 3 + c ^ 3 = d ^ 3 →
    (3 ∣ a → 3 ∣ b ∨ 3 ∣ c ∨ 3 ∣ d)

def H2 : Prop := ∀ a b c d : ℕ, (3 ∣ b → 3 ∣ a ∨ 3 ∣ c ∨ 3 ∣ d)

def H3 : Prop := ∀ a b c d : ℕ, (3 ∣ c → 3 ∣ a ∨ 3 ∣ b ∨ 3 ∣ d)

def H4 : Prop := ∀ a b c d : ℕ, (3 ∣ d → 3 ∣ a ∨ 3 ∣ b ∨ 3 ∣ c)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_282904.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_282904_R1
