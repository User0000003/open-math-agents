import OMAStatements.S_mo_244593

-- Reduction mo-244593.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_244593_R1

open OMA.S_mo_244593

def H1 : Prop := (∀ k b, k < 3 → mean k b = 0)

def H2 : Prop := (∀ k b, mean (k+3) b = (squareSeed k b).card / ((sample (k+3) b).card : ℚ))

def H3 : Prop := (∀ k t b, frequency (k+3) t b * t =
      ((squareSeed k b).filter (fun A => (anchors square A).card=t)).card)

def H4 : Prop := (∀ k t b, 0 < frequency k t b ↔ t < k+1 ∧ 4*(k+1) ≤ (k+2-t)^2)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_244593.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_244593_R1
