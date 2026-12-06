import OMAStatements.S_mo_374265

-- Reduction mo-374265.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_374265_R1

open OMA.S_mo_374265

def H1 : Prop := IsOpen (Set.univ : Set ℂ)

def H2 : Prop := Differentiable ℂ F

def H3 : Prop := S = {z : ℂ | z.re = 0 ∧ |z.im| < 1}

def H4 : Prop := closure S = {z : ℂ | z.re = 0 ∧ |z.im| ≤ 1} ∧ IsCompact (closure S) ∧ closure S ⊆ (Set.univ : Set ℂ) ∧ (0 : ℂ) ∈ S ∧ u 0 = 0 ∧ (∀ z ∈ closure S, u z ≤ u 0) ∧ (∃ z ∈ S, u z ≠ u 0)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_374265.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_374265_R1
