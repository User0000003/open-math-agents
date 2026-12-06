import OMAStatements.S_mo_195478

-- Reduction mo-195478.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_195478_R1

open OMA.S_mo_195478

def H1 : Prop := (∀ (n : ℕ) (M W : Matrix (Fin n) (Fin n) ℝ), IsZeroOne M → IsZeroOne W → W.rank = 1 →
      (IsZeroOne (M + W) → M.rank ≤ (M + W).rank + 1 ∧ (M + W).rank ≤ M.rank + 1) ∧
      (IsZeroOne (M - W) → M.rank ≤ (M - W).rank + 1 ∧ (M - W).rank ≤ M.rank + 1))

def H2 : Prop := (∃ (n : ℕ) (M W : Matrix (Fin n) (Fin n) ℝ), IsZeroOne M ∧ IsZeroOne W ∧ W.rank = 1 ∧
      IsZeroOne (M + W) ∧ (M + W).rank = M.rank + 1)

def H3 : Prop := (∃ (n : ℕ) (M W : Matrix (Fin n) (Fin n) ℝ), IsZeroOne M ∧ IsZeroOne W ∧ W.rank = 1 ∧
      IsZeroOne (M + W) ∧ (M + W).rank + 1 = M.rank)

def H4 : Prop := (∃ (n : ℕ) (M W : Matrix (Fin n) (Fin n) ℝ), IsZeroOne M ∧ IsZeroOne W ∧ W.rank = 1 ∧
      IsZeroOne (M - W) ∧ (M - W).rank = M.rank + 1) ∧ (∃ (n : ℕ) (M W : Matrix (Fin n) (Fin n) ℝ), IsZeroOne M ∧ IsZeroOne W ∧ W.rank = 1 ∧
      IsZeroOne (M - W) ∧ (M - W).rank + 1 = M.rank)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_195478.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_195478_R1
