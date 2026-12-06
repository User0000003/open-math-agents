import OMAStatements.S_mo_259331

-- Reduction mo-259331.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_259331_R1

open OMA.S_mo_259331

def H1 : Prop := ∀ (n : ℕ) (c : ℝ), 0 < n → 0 < c → c < 1 →
    0 < delta n c

def H2 : Prop := ∀ (n : ℕ) (c : ℝ), delta n c < 1

def H3 : Prop := ∀ (n : ℕ) (c : ℝ), (∀ k ≤ n, kernel n c (potential n c) k ≤ (1-delta n c)*potential n c k)

def H4 : Prop := ∀ (n : ℕ) (c : ℝ), (∀ t k, k ≤ n → (1-r n c)*survival n c t k ≤ potential n c k*(1-delta n c)^t) ∧ (∀ T k, k ≤ n → delta n c*(1-r n c)*(∑ t ∈ Finset.range T, survival n c t k) ≤ potential n c k)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_259331.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_259331_R1
