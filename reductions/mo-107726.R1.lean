import OMAStatements.S_mo_107726

-- Reduction mo-107726.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_107726_R1

open OMA.S_mo_107726

def H1 : Prop := ∅ ∈ S

def H2 : Prop := (∀ y ∈ S, ∀ z ∈ S, y ∪ z ∈ S)

def H3 : Prop := (J L).card = 3

def H4 : Prop := (J S).card = 4 ∧ (J L).card < (J S).card

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_107726.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_107726_R1
