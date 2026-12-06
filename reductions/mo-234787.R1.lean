import OMAStatements.S_mo_234787

-- Reduction mo-234787.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_234787_R1

open OMA.S_mo_234787

def H1 : Prop := IsProbabilityMeasure P

def H2 : Prop := IndepFun X₁ X₂ P

def H3 : Prop := Measurable[MeasurableSpace.comap (fun ω => (X₁ ω, X₂ ω)) inferInstance] Y

def H4 : Prop := IndepFun Y X₂ P ∧ ¬ Measurable[MeasurableSpace.comap X₁ inferInstance] Y

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_234787.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_234787_R1
