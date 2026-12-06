import OMAStatements.S_mo_144206

-- Reduction mo-144206.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_144206_R1

open OMA.S_mo_144206

def H1 : Prop := eps ≠ 0

def H2 : Prop := eps*eps = 0

def H3 : Prop := (∀ x : A, eps*x=0 ↔ ∃ y : A, eps*y=x)

def H4 : Prop := (∀ x : A, x.fst=1 → eps*x ≠ 0)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_144206.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_144206_R1
