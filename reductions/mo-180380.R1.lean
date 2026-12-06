import OMAStatements.S_mo_180380

-- Reduction mo-180380.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_180380_R1

open OMA.S_mo_180380

def H1 : Prop := ∀ a T o : ℝ, (∀ ε t : ℝ,
      HasDerivAt (fun s : ℝ => Real.exp (a*s + ε*(T*s^2/2 - s^3/3)))
        ((a + ε*t*(T-t)) * Real.exp (a*t + ε*(T*t^2/2 - t^3/3))) t)

def H2 : Prop := ∀ a T o : ℝ, (∀ ε : ℝ, Real.exp (a*0 + ε*(T*0^2/2 - 0^3/3)) = 1)

def H3 : Prop := ∀ a T o : ℝ, (0*(T-0) = 0 ∧ T*(T-T) = 0)

def H4 : Prop := ∀ a T o : ℝ, HasDerivAt (fun ε : ℝ => o * Real.exp (a*T + ε*(T*T^2/2 - T^3/3)))
      (o * Real.exp (a*T) * T^3/6) 0

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_180380.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_180380_R1
