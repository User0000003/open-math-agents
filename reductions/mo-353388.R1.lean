import OMAStatements.S_mo_353388

-- Reduction mo-353388.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_353388_R1

open OMA.S_mo_353388

def H1 : Prop := (∀ p q r : ℕ, p.Prime → q.Prime → r.Prime →
    (3*p^2 + q^2 = r^2 + 3 ↔ ∃ d e : ℕ,
      0 < d ∧ d < e ∧ d*e = 3*(p^2-1) ∧ d%2 = e%2 ∧
      q = (e-d)/2 ∧ r = (e+d)/2))

def H2 : Prop := Nat.Prime 5

def H3 : Prop := Nat.Prime 17

def H4 : Prop := Nat.Prime 19 ∧ 3*(5:ℕ)^2 + 17^2 = 19^2 + 3

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_353388.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_353388_R1
