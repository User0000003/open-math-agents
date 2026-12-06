import OMAStatements.S_mo_228204

-- Reduction mo-228204.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_228204_R1

open OMA.S_mo_228204

def H1 : Prop := (∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] (U V : Submodule ℝ H)
        (x y : H), x ∈ U → y ∈ V → ⟪x,x⟫=1 → ⟪y,y⟫=1 →
      (bounded U V ⟪x,y⟫ ↔
        (∀ u ∈ U, ⟪u,x⟫=0 → ⟪u,y⟫=0) ∧ (∀ v ∈ V, ⟪v,y⟫=0 → ⟪x,v⟫=0) ∧
        ∀ u ∈ U, ∀ v ∈ V, ⟪u,x⟫=0 → ⟪v,y⟫=0 →
          ⟪u,v⟫^2 ≤ ⟪x,y⟫^2 * ⟪u,u⟫ * ⟪v,v⟫))

def H2 : Prop := IsProbabilityMeasure joint

def H3 : Prop := joint ≪ volume

def H4 : Prop := joint.map Prod.fst = μX ∧ joint.map Prod.snd = ν ∧ (∀ (m : ℝ) (v : ℝ≥0), μX ≠ gaussianReal m v) ∧ centered μX id ∧ centered ν id ∧ (∫ x,x^2 ∂μX)=5/2 ∧ (∫ y,y^2 ∂ν)=2 ∧ (∫ p,p.1*p.2 ∂joint)=5/4 ∧ squaredCorrelation id id=5/16 ∧ IsGreatest attainable (5/16)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_228204.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_228204_R1
