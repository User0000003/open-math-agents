import OMAStatements.S_mo_143065

-- Reduction mo-143065.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_143065_R1

open OMA.S_mo_143065

def H1 : Prop := IsDomain O

def H2 : Prop := (∀ z : O, 0 ≤ N z ∧ (N z = 0 ↔ z = 0))

def H3 : Prop := (∀ a b : O, b ≠ 0 → ∃ q r : O, a = q * b + r ∧ N r < N b)

def H4 : Prop := Chain false A B 5 ∧ (∀ k, Chain false A B k → 5 ≤ k) ∧ Chain true A B 6 ∧ (∀ k, Chain true A B k → k = 6)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_143065.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_143065_R1
