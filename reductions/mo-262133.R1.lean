import OMAStatements.S_mo_262133

-- Reduction mo-262133.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_262133_R1

open OMA.S_mo_262133

def H1 : Prop := ∀ (N : ℕ) (w t : ℝ), 0 < N →
  (∑ _i ∈ Finset.range N, t)/(N : ℝ)=t

def H2 : Prop := ∀ (N : ℕ) (w t : ℝ), (((w+t)^2+(w-t)^2)/2-w^2=t^2)

theorem main : H1 → H2 → type_of% @OMA.S_mo_262133.main := by
  intro h1 h2
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2⟩

end OMA.R_mo_262133_R1
