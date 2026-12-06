import OMAStatements.S_mo_207082

-- Reduction mo-207082.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_207082_R1

open OMA.S_mo_207082

def H1 : Prop := ∀ d : ℕ, 1 ≤ d →
      (∀ N : ℕ, Summable (fun n : ℕ => surv d N n 0))

def H2 : Prop := ∀ d : ℕ, (fun N : ℕ => expectedExitTime d N) =Θ[Filter.atTop] (fun N : ℕ => (N : ℝ) ^ 2)

theorem main : H1 → H2 → type_of% @OMA.S_mo_207082.main := by
  intro h1 h2
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2⟩

end OMA.R_mo_207082_R1
