import OMAStatements.S_mo_152194

-- Reduction mo-152194.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_152194_R1

open OMA.S_mo_152194

def H1 : Prop := ∀ a : ℝ, a ≠ 0 →
  (∀ k : ℤ, k ≠ 0 → |a| ≤ |(k : ℝ)*a|)

def H2 : Prop := ∀ a : ℝ, (∃ k : ℤ, k ≠ 0 ∧ |(k : ℝ)*a| = |a|)

def H3 : Prop := ∀ a : ℝ, ((|a| / 2) / |a| = (1 : ℝ) / 2)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_152194.main := by
  intro h1 h2 h3
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3⟩

end OMA.R_mo_152194_R1
