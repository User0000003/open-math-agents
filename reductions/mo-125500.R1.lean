import OMAStatements.S_mo_125500

-- Reduction mo-125500.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_125500_R1

open OMA.S_mo_125500

def H1 : Prop := ∀ l : ℝ, 0 < l →
      (∀ x : ℝ, 0 < x → 0 ≤ f l x)

def H2 : Prop := ∀ l : ℝ, IntegrableOn (f l) (Set.Ioi 0)

def H3 : Prop := ∀ l : ℝ, ∫ x in Set.Ioi (0 : ℝ), f l x = 1

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_125500.main := by
  intro h1 h2 h3
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3⟩

end OMA.R_mo_125500_R1
