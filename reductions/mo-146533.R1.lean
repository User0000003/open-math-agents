import OMAStatements.S_mo_146533

-- Reduction mo-146533.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_146533_R1

open OMA.S_mo_146533

def H1 : Prop := ContDiff ℝ ⊤ (fun z : G × M => act z.1 z.2)

def H2 : Prop := (∀ p : M, act 0 p = p)

def H3 : Prop := (∀ g h : G, ∀ p : M, act (g + h) p = act g (act h p))

def H4 : Prop := (∀ g : G, act g (0 : M) = 0 ↔ g.1 = 0) ∧ (0 : M) ∈ S ∧ (∀ g : G, g.1 = 0 → ∀ p ∈ S, act g p ∈ S) ∧ (∀ g : G, (act g '' S ∩ S).Nonempty → g.1 = 0) ∧ (∃ e : (ℝ × N) ≃ₜ M,
      (∀ t : ℝ, ∀ p : N, e (t, p) = act (t, 0) (0, p)) ∧
      ContDiff ℝ ⊤ e ∧ ContDiff ℝ ⊤ e.symm) ∧ (∀ b : ℝ, fderiv ℝ (shear b) 0 = ContinuousLinearMap.id ℝ N) ∧ ¬ (∃ W : Set M, IsOpen W ∧ (0 : M) ∈ W ∧
      ∀ p ∈ W, ∃ t : ℝ, ∃ v : M,
        (∀ b : ℝ, act (0, b) v = v) ∧ p = act (t, 0) v)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_146533.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_146533_R1
