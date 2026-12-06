import OMAStatements.S_mo_286943

-- Reduction mo-286943.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_286943_R1

open OMA.S_mo_286943

def H1 : Prop := (∀ v, gate false (gate true (gate false v)) = swap v)

def H2 : Prop := (∃ v, v ≠ swap v)

def H3 : Prop := (∀ i, ∃ v, gate i v ≠ swap v)

def H4 : Prop := (∀ i j, ∃ v, gate i (gate j v) ≠ swap v)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_286943.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_286943_R1
