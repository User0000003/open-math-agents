import OMAStatements.S_mo_374341

-- Reduction mo-374341.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_374341_R1

open OMA.S_mo_374341

def H1 : Prop := ∀ K : ℕ, (∀ x : Fin K → ℕ, Succeq x x)

def H2 : Prop := ∀ K : ℕ, (∀ x y : Fin K → ℕ, Succeq x y → Succeq y x → x = y)

def H3 : Prop := ∀ K : ℕ, (∀ x y z : Fin K → ℕ, Succeq x y → Succeq y z → Succeq x z)

def H4 : Prop := ∀ K : ℕ, (∀ x y : Fin K → ℕ, Succeq x y ∨ Succeq y x)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_374341.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_374341_R1
