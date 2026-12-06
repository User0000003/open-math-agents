import OMAStatements.S_mo_447673
import Mathlib

/-!
The square root vanishes exactly when the radicand does: for a nonzero scale k and a point x to the right of a, the equation k * sqrt (x - a) = 0 is equivalent to x = a.
-/

theorem OMA.solution : type_of% @OMA.S_mo_447673.main := by
  intro a k x hk hax
  rw [mul_eq_zero]
  constructor
  · rintro (h | h)
    · exact absurd h hk
    · have h2 : Real.sqrt (x - a) * Real.sqrt (x - a) = 0 := by rw [h]; ring
      have hx : x - a = 0 := by
        rw [← Real.mul_self_sqrt (by linarith : (0:ℝ) ≤ x - a)]
        exact h2
      linarith
  · intro h
    right
    rw [h, sub_self, Real.sqrt_zero]
