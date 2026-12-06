import OMAStatements.S_mo_269421
import Mathlib

/-!
# Reflections on `S¹` and `S²`: orthogonality and determinant signs

`R = diag(1, -1)` acting on `H₁(S¹)` and `S = diag(-1, 1, 1)` acting on `H₂(S²)` are the
homology actions of the reflections in a circle and in a sphere.  Both are orthogonal
involutions, both have determinant `-1`, and the product therefore has determinant `1`: the
product involution on `S¹ × S²` is orientation preserving while its action on `H₁` reverses
orientation.  The matrix identities are checked entrywise and the determinants by the product
of the diagonal entries.
-/

theorem OMA.solution : type_of% @OMA.S_mo_269421.main := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
    have h : (fun i : Fin 2 => (![1, -1] : Fin 2 → ℝ) i * ![1, -1] i) = 1 := by
      funext i; fin_cases i <;> norm_num
    rw [h]
    exact Matrix.diagonal_one
  · rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
    have h : (fun i : Fin 3 => (![-1, 1, 1] : Fin 3 → ℝ) i * ![-1, 1, 1] i) = 1 := by
      funext i; fin_cases i <;> norm_num
    rw [h]
    exact Matrix.diagonal_one
  · rw [Matrix.diagonal_mul_diagonal]
    have h : (fun i : Fin 2 => (![1, -1] : Fin 2 → ℝ) i * ![1, -1] i) = 1 := by
      funext i; fin_cases i <;> norm_num
    rw [h]
    exact Matrix.diagonal_one
  · rw [Matrix.diagonal_mul_diagonal]
    have h : (fun i : Fin 3 => (![-1, 1, 1] : Fin 3 → ℝ) i * ![-1, 1, 1] i) = 1 := by
      funext i; fin_cases i <;> norm_num
    rw [h]
    exact Matrix.diagonal_one
  · simp [Matrix.det_diagonal, Fin.prod_univ_two] <;> norm_num
  · simp [Matrix.det_diagonal, Fin.prod_univ_three] <;> norm_num
  · simp [Matrix.det_diagonal, Fin.prod_univ_two, Fin.prod_univ_three] <;> norm_num
