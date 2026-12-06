import OMAStatements.S_mo_106267

-- Reduction mo-106267.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_106267_R1

open OMA.S_mo_106267

def H1 : Prop := (∀ p, p.Prime → (p ∈ S (f ^ 3) ↔ p % 8 = 3))

def H2 : Prop := (∀ p, p.Prime → (p ∈ S (f ^ 5) ↔ p % 8 = 5))

def H3 : Prop := (∀ p, p.Prime → (p ∈ S (f ^ 7) ↔ p % 16 = 7))

def H4 : Prop := (∀ p, p.Prime → (p ∈ S (f ^ 19) ↔ p % 32 = 19 ∨ p % 32 = 27)) ∧ ∀ p, p.Prime → (p ∈ S (f ^ 21) ↔ p % 32 = 21 ∨ p % 32 = 29)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_106267.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_106267_R1
