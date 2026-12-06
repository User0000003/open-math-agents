import OMAStatements.S_mo_295150
import Mathlib.Tactic.Ring

open OMA.S_mo_295150 MvPolynomial

-- The fourth invariant (r squared) written out without exponents and without coefficients,
-- so that linearity and the Leibniz rule for `pderiv` apply with no coefficient bookkeeping.
private lemma hr2 :
    x ^ 2 + y ^ 2 + z ^ 2 + 2 * w * t * u + v * w * u ^ 2 =
      x * x + y * y + z * z + (w * t * u + w * t * u) + v * (w * (u * u)) := by
  ring

theorem OMA.solution : type_of% @OMA.S_mo_295150.main := by
  intro i j
  fin_cases j
  · fin_cases i <;>
      (unfold act
       rw [Fin.sum_univ_seven]
       simp [fields, invariants, pderiv_X, pderiv_C, pderiv_one, map_add, pderiv_mul, pderiv_pow]
       try ring)
  · fin_cases i <;>
      (unfold act
       rw [Fin.sum_univ_seven]
       simp [fields, invariants, pderiv_X, pderiv_C, pderiv_one, map_add, pderiv_mul, pderiv_pow]
       try ring)
  · fin_cases i <;>
      (unfold act
       rw [Fin.sum_univ_seven]
       simp [fields, invariants, pderiv_X, pderiv_C, pderiv_one, map_add, pderiv_mul, pderiv_pow]
       try ring)
  · change act (fields i) (x ^ 2 + y ^ 2 + z ^ 2 + 2 * w * t * u + v * w * u ^ 2) = 0
    rw [hr2]
    fin_cases i <;>
      (unfold act
       rw [Fin.sum_univ_seven]
       simp [fields, pderiv_X, pderiv_one, map_add, pderiv_mul]
       try ring)
