import OMAStatements.S_mo_272981
import Mathlib

/-!
Exponentiating a diagonal matrix scales rows: exp of diagonal r * diagonal a has diagonal entries (exp a_i) ^ r_i.
-/

theorem OMA.solution : type_of% @OMA.S_mo_272981.main := by
  intro n r a
  rw [Matrix.diagonal_mul_diagonal, Matrix.exp_diagonal, Pi.exp_def]
  congr 1
  funext i
  rw [← Real.exp_eq_exp_ℝ, mul_comm, Real.exp_mul]
  exact rfl
