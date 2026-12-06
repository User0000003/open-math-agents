import OMAStatements.S_mo_306964

-- Reduction mo-306964.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_306964_R1

open OMA.S_mo_306964

def H1 : Prop := ContDiff ℝ ⊤ (fun z : ℂ => -z)

def H2 : Prop := Function.Involutive (fun z : ℂ => -z)

def H3 : Prop := (∀ z : ℂ, -z = z ↔ z = 0)

def H4 : Prop := Topology.IsQuotientMap (fun z : ℂ => z ^ 2) ∧ (∀ z w : ℂ, z ^ 2 = w ^ 2 ↔ z = w ∨ z = -w)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_306964.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_306964_R1
