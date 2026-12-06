import OMAStatements.S_mo_115558

-- Reduction mo-115558.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_115558_R1

open OMA.S_mo_115558

def H1 : Prop := ∀ c : ℝ, 0 < c →
      IsLeastMajorant c 1 (fun z => z.1 / c)

def H2 : Prop := ∀ c : ℝ, (∀ k : ℕ, 2 ≤ k → ¬ ∃ g : ℝ × ℝ → ℝ, IsLeastMajorant c k g)

theorem main : H1 → H2 → type_of% @OMA.S_mo_115558.main := by
  intro h1 h2
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2⟩

end OMA.R_mo_115558_R1
