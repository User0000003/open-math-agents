import OMAStatements.S_mo_31577

-- Reduction mo-31577.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_31577_R1

open OMA.S_mo_31577

def H1 : Prop := ∀ NC : Set Input, threeColorable ⊂ NC →
    NC ∩ threeColorable = threeColorable

def H2 : Prop := ∀ NC : Set Input, InNP (NC ∩ threeColorable)

def H3 : Prop := ∀ NC : Set Input, PromiseNP (NC ∩ threeColorable) (NC \ threeColorable)

def H4 : Prop := ∀ NC : Set Input, ((∃ L, InNP L ∧ NC ∩ threeColorable = L ∧ NC \ threeColorable = Lᶜ) ↔
      NC = Set.univ)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_31577.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_31577_R1
