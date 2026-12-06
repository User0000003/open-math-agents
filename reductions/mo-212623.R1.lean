import OMAStatements.S_mo_212623

-- Reduction mo-212623.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_212623_R1

open OMA.S_mo_212623

def H1 : Prop := ([100,400,450,150] : List ℕ).sum = 1100

def H2 : Prop := ([100,40,400] : List ℕ).sum = 540

def H3 : Prop := (([100,400,450,150,100,40,400,170] : List ℕ) : Multiset ℕ) =
      (([40,170,100,450,100,150,400,400] : List ℕ) : Multiset ℕ)

def H4 : Prop := (∀ x ∈ ([40,170,100,450] : List ℕ), x ≤ 450) ∧ (∀ x ∈ ([100,150,400,400] : List ℕ), x ≤ 400) ∧ 450 ∈ ([40,170,100,450] : List ℕ) ∧ 400 ∈ ([100,150,400,400] : List ℕ) ∧ 450 + 400 = (850 : ℕ)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_212623.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_212623_R1
