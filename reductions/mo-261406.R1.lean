import OMAStatements.S_mo_261406

-- Reduction mo-261406.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_261406_R1

open OMA.S_mo_261406

def H1 : Prop := Function.Injective root

def H2 : Prop := (∀ k : ℤ, pair (root k) (root k) = 2)

def H3 : Prop := (∀ (k : ℤ) (x y : V), pair (reflect k x) (reflect k y) = pair x y)

def H4 : Prop := (∀ (k : ℤ) (x : V), reflect k (reflect k x) = x)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_261406.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_261406_R1
