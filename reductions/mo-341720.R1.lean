import OMAStatements.S_mo_341720

-- Reduction mo-341720.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_341720_R1

open OMA.S_mo_341720

def H1 : Prop := comm H E = 2 • E

def H2 : Prop := comm H F = -2 • F

def H3 : Prop := comm E F = H

def H4 : Prop := F *ᵥ v = 0 ∧ H *ᵥ v = -v ∧ (E *ᵥ v) ≠ 0 ∧ star E * J = -(J * F) ∧ star H * J = J * H ∧ (∀ z : ℂ, z ≠ 0 → 0 < q (z • v)) ∧ q v = 1 ∧ q (E *ᵥ v) = -1 ∧ J.det ≠ 0

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_341720.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_341720_R1
