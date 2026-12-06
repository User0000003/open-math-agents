import OMAStatements.S_mo_253087

-- Reduction mo-253087.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_253087_R1

open OMA.S_mo_253087

def H1 : Prop := ∀ θ t : ℝ, (Real.sin t*Real.cos θ)^2 + (Real.sin t*Real.sin θ)^2 + (Real.cos t)^2 = 1

def H2 : Prop := ∀ θ t : ℝ, (Real.sin 0*Real.cos θ, Real.sin 0*Real.sin θ, Real.cos 0) = (0,0,1)

def H3 : Prop := ∀ θ t : ℝ, (Real.sin Real.pi*Real.cos θ, Real.sin Real.pi*Real.sin θ, Real.cos Real.pi) = (0,0,-1)

def H4 : Prop := ∀ θ t : ℝ, deriv (fun u => deriv (fun s => Real.sin s*Real.cos θ) u) t = -(Real.sin t*Real.cos θ) ∧ deriv (fun u => deriv (fun s => Real.sin s*Real.sin θ) u) t = -(Real.sin t*Real.sin θ) ∧ deriv (fun u => deriv Real.cos u) t = -Real.cos t

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_253087.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_253087_R1
