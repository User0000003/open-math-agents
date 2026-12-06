import OMAStatements.S_mo_230986

-- Reduction mo-230986.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_230986_R1

open OMA.S_mo_230986

def H1 : Prop := (∀ r : R, recover (cob r) = r)

def H2 : Prop := ∀ δ : D, (∀ u v, δ E u v = -w H E u v / 2 ∧ δ F u v = -w H F u v / 2 ∧ δ H u v = 0) → (∀ X ∈ ({E,F,H} : Set M), cob (recover δ) X = δ X)

def H3 : Prop := ∀ g : M, g.det = 1 →
 bracket δ g (0,0) (0,1) = -(g 0 0 * g 0 1)/2

def H4 : Prop := bracket δ g (0,0) (1,0) = -(g 0 0 * g 1 0)/2 ∧ bracket δ g (0,0) (1,1) = -(g 0 1 * g 1 0) ∧ bracket δ g (0,1) (1,0) = 0 ∧ bracket δ g (0,1) (1,1) = -(g 0 1 * g 1 1)/2 ∧ bracket δ g (1,0) (1,1) = -(g 1 0 * g 1 1)/2

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_230986.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_230986_R1
