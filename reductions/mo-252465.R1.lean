import OMAStatements.S_mo_252465

-- Reduction mo-252465.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_252465_R1

open OMA.S_mo_252465

def H1 : Prop := ∀ n : ℕ, 0 < n →
    (∀ (d a b : ℤ), a * d + b * (Nat.totient n : ℤ) = 1 →
      ∀ h : (ZMod n)ˣ, (h ^ a) ^ d = h)

def H2 : Prop := ∀ n : ℕ, (∀ d : ℤ, (∃ a b : ℤ, a * d + b * (Nat.totient n : ℤ) = 1) ↔
      Int.gcd d (Nat.totient n : ℤ) = 1)

theorem main : H1 → H2 → type_of% @OMA.S_mo_252465.main := by
  intro h1 h2
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2⟩

end OMA.R_mo_252465_R1
