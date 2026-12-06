import OMAStatements.S_mo_258686

-- Reduction mo-258686.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_258686_R1

open OMA.S_mo_258686

def H1 : Prop := CompactSpace G

def H2 : Prop := T2Space G

def H3 : Prop := IsTopologicalGroup G

def H4 : Prop := ConnectedSpace G ∧ ¬ DiscreteTopology G ∧ ¬ (∃ U : Set G, IsOpen U ∧ (1 : G) ∈ U ∧
      ∀ x ∈ U, ∀ m : ℕ, 0 < m → ∃! y : G, y ∈ U ∧ y ^ m = x)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_258686.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_258686_R1
