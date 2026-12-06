import OMAStatements.S_mo_260522

-- Reduction mo-260522.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_260522_R1

open OMA.S_mo_260522

def H1 : Prop := (∀ j, 0 < cycleExample j j)

def H2 : Prop := (∀ i j, i≠j → cycleExample i j ≤ 0)

def H3 : Prop := (∀ j, (∑ i,cycleExample i j)=0 ∧
      (∑ i ∈ univ.erase j, |cycleExample i j|)=cycleExample j j)

def H4 : Prop := cycleExample.det=0 ∧ cycleExampleᵀ≠cycleExample ∧ (∀ Q H : Mat 5, Qᵀ*Q=1 → H.PosSemidef → cycleExample=Q*H →
      direction ⬝ᵥ (Q*ᵥdirection) < 0 ∧ ∃ z∈spectrum ℂ (complexify Q),z.re < 0) ∧ (∀ (W V : Mat 5) (d : Fin 5 → ℝ), Wᵀ*W=1 → Vᵀ*V=1 → (∀ i, 0≤d i) →
      cycleExample=W*diagonal d*Vᵀ → ∃ z∈spectrum ℂ (complexify (W*Vᵀ)),z.re < 0)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_260522.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_260522_R1
