import OMAStatements.S_mo_270683

-- Reduction mo-270683.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_270683_R1

open OMA.S_mo_270683

def H1 : Prop := ∀ a : ℝ, 1 < a →
    StrictMono (fun x : ℝ => a*x-1)

def H2 : Prop := ∀ a : ℝ, (∀ x : ℝ, 1 ≤ x → 0 ≤ a*x-1 ∧ a*x-1 < a*x ∧ a*x-1 < a*x + Real.sqrt x)

def H3 : Prop := ∀ a : ℝ, Filter.Tendsto (fun x : ℝ => (a*x-1)/x) Filter.atTop (nhds a)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_270683.main := by
  intro h1 h2 h3
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3⟩

end OMA.R_mo_270683_R1
