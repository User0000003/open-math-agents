import OMAStatements.S_mo_143865

-- Reduction mo-143865.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_143865_R1

open OMA.S_mo_143865

def H1 : Prop := ∀ a : ℝ, 0 < a → (∃ x, Recurs a x)

def H2 : Prop := ∀ a : ℝ, ∀ x, Recurs a x →
    (∀ r : ℝ, 0 < r → (OrderOf x (fun n => (n:ℝ)^r) ↔
      (a < 1 ∧ r=1) ∨ (1 ≤ a ∧ a < 2 ∧ r=2) ∨
        (2 < a ∧ r=1+Real.log a/Real.log 2)))

def H3 : Prop := ∀ a : ℝ, (a=2 → OrderOf x (fun n => (n:ℝ)^2*Real.log n))

def H4 : Prop := ∀ a : ℝ, (∀ i j : ℕ, 0 < i → 0 < j →
      (x (i+j)=cost a x i j ↔
        (a < 1 ∧ (i=1 ∨ j=1)) ∨ a=1 ∨ (1 < a ∧ i ≤ j+1 ∧ j ≤ i+1)))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_143865.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_143865_R1
