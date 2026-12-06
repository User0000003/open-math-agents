import OMAStatements.S_mo_371425
import Mathlib

/-!
On the real line a ball of radius r has diameter 2r, so the normalized diameter is 2.
-/

theorem OMA.solution : type_of% @OMA.S_mo_371425.main := by
  intro p r hr
  have hle : Metric.diam (Metric.ball p r) ≤ 2 * r := Metric.diam_ball hr.le
  have hge : 2 * r ≤ Metric.diam (Metric.ball p r) := by
    refine le_of_forall_pos_le_add ?_
    intro e he
    rcases le_or_gt (2 * r) e with hbig | hsmall
    · have hnn : (0 : ℝ) ≤ Metric.diam (Metric.ball p r) := Metric.diam_nonneg
      linarith
    · have ht : 0 < r - e / 2 := by linarith
      have hmem1 : p + (r - e / 2) ∈ Metric.ball p r := by
        rw [Metric.mem_ball, Real.dist_eq, show p + (r - e / 2) - p = r - e / 2 by ring,
          abs_of_pos ht]
        linarith
      have hmem2 : p - (r - e / 2) ∈ Metric.ball p r := by
        rw [Metric.mem_ball, Real.dist_eq, show p - (r - e / 2) - p = -(r - e / 2) by ring,
          abs_neg, abs_of_pos ht]
        linarith
      have hd := Metric.dist_le_diam_of_mem (Metric.isBounded_ball) hmem1 hmem2
      rw [Real.dist_eq, show p + (r - e / 2) - (p - (r - e / 2)) = 2 * (r - e / 2) by ring,
        abs_of_pos (by linarith)] at hd
      linarith
  have hd : Metric.diam (Metric.ball p r) = 2 * r := le_antisymm hle hge
  rw [hd]
  field_simp
