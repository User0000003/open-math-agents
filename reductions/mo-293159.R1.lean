import OMAStatements.S_mo_293159

-- Reduction mo-293159.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_293159_R1

open OMA.S_mo_293159

def H1 : Prop := ∀ m : ℕ, 0 < m →
    (G m).PosDef

def H2 : Prop := ∀ m : ℕ, ((G m)^0).trace = (m : ℝ)

def H3 : Prop := ∀ m : ℕ, (∀ k : ℕ, ((G m)^(k+1)).trace =
      -PowerSeries.coeff k (PowerSeries.derivative ℝ (Q m) * (Q m)⁻¹))

def H4 : Prop := ∀ m : ℕ, (CFC.log (G m)).trace = Real.log (weight (Finset.univ : Finset (Fin m)))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_293159.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_293159_R1
