import OMAStatements.S_mo_298936

-- Reduction mo-298936.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_298936_R1

open OMA.S_mo_298936

def H1 : Prop := (∀ ε : ℝ, 0 < ε →
      kernel ε 0 = (0,1) ∧
      (∀ t, HasDerivAt (kernel ε)
        (-ε * (kernel ε t).1 + (kernel ε t).2, -ε * (kernel ε t).2) t) ∧
      (∀ f : ℝ → ℝ, Integrable f → ∀ t ∈ Set.Icc (0:ℝ) 1,
        ‖response ε f t‖ ≤ ∫ s in 0..t, |f s|))

def H2 : Prop := Integrable input

def H3 : Prop := (∫ s in Set.Ioi (0:ℝ), |input s|) = 1

def H4 : Prop := (∀ K : ℝ, ∃ ε t : ℝ, 0 < ε ∧ 1 < t ∧ K < ‖response ε input t‖)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_298936.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_298936_R1
