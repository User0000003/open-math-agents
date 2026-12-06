import OMAStatements.S_mo_167926

-- Reduction mo-167926.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_167926_R1

open OMA.S_mo_167926

def H1 : Prop := Algebra.FinitePresentation ℚ A₀

def H2 : Prop := Algebra.FinitePresentation ℚ B₀

def H3 : Prop := Module.Flat ℤ ℚ

def H4 : Prop := Module.Flat ℚ A₀ ∧ Module.Flat ℚ B₀ ∧ Function.Bijective (mapBaseChange ℚ A₀ B₀) ∧ ¬ Algebra.Etale A₀ B₀ ∧ Algebra.FinitePresentation K₂ A₂ ∧ Algebra.FinitePresentation K₂ B₂ ∧ Module.Flat K₂ A₂ ∧ Module.Flat K₂ B₂ ∧ IsReduced B₂ ∧ Function.Bijective (mapBaseChange K₂ A₂ B₂) ∧ ¬ Algebra.Etale A₂ B₂

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_167926.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_167926_R1
