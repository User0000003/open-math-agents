import OMAStatements.S_mo_186500
import Mathlib

/-! # Two commuting-example matrices

`A = diag(1,2)` is symmetric with determinant `2`; `B` is the all-ones matrix,
symmetric of rank one, so its determinant vanishes while `B` itself does not.
Their products differ, because `A` and `B` do not commute.
-/

open OMA.S_mo_186500

theorem OMA.solution : type_of% @OMA.S_mo_186500.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [A]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [B]
  · rw [Matrix.det_fin_two]
    norm_num [A]
  · rw [Matrix.det_fin_two]
    norm_num [B]
  · intro h
    have := congrFun (congrFun h 0) 0
    norm_num [B] at this
  · intro h
    have h01 : (A * B) 0 1 = (B * A) 0 1 := by rw [h]
    norm_num [A, B, Matrix.mul_apply, Fin.sum_univ_two] at h01
