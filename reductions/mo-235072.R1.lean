import OMAStatements.S_mo_235072

-- Reduction mo-235072.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_235072_R1

open OMA.S_mo_235072

def H1 : Prop := box [] = 1/2

def H2 : Prop := (∀ w, box (false :: w) = box w / (1 + box w))

def H3 : Prop := (∀ w, box (true :: w) = 1 / (2 - box w))

def H4 : Prop := Function.Injective dyadic ∧ (∀ n k : ℕ, k < 2^n → ∃ w, dyadic w = ((2*k+1 : ℕ) : ℚ) / 2^(n+1))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_235072.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_235072_R1
