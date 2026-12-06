import OMAStatements.S_mo_69588
import Mathlib

/-!
For J <= 0 the equation -x + J*arctan x = 0 has the single solution x = 0, because arctan x has the sign of x and J does not flip it.
-/

theorem OMA.solution : type_of% @OMA.S_mo_69588.main := by
  intro J x hJ
  constructor
  · intro h
    by_cases hx : x = 0
    · exact hx
    rcases lt_or_gt_of_ne hx with hneg | hpos
    · have ha : Real.arctan x < 0 := Real.arctan_lt_zero.mpr hneg
      have hge : 0 ≤ J * Real.arctan x := mul_nonneg_of_nonpos_of_nonpos hJ ha.le
      linarith
    · have ha : 0 < Real.arctan x := Real.arctan_pos.mpr hpos
      have hle : J * Real.arctan x ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hJ ha.le
      linarith
  · rintro rfl
    simp
