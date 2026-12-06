import OMAStatements.S_mo_232822

-- Reduction mo-232822.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_232822_R1

open OMA.S_mo_232822

def H1 : Prop := (law.map (fun ω => (X ω,Y ω))) ≪ volume

def H2 : Prop := law.map (fun ω : Ω => ω.2.1) = gaussianReal 0 1

def H3 : Prop := IndepFun (fun ω : Ω => ω.2.1) (fun ω => (X ω,Y ω)) law

def H4 : Prop := mmse mX = variance Y law ∧ variance Y law = 1 ∧ mmse mZ = 1/2 ∧ mmse (mX ⊔ mZ)/mmse mZ < mmse mX/variance Y law ∧ ENNReal.ofReal (1-mmse mX/variance Y law)*info Y Z < info X Z

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_232822.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_232822_R1
