import OMAReductions.R_mo_480766_R1
import Mathlib

/-!
Step `mo-480766.R1.H1`: the two evaluations `(-1)^4 + (-1)^3 + (-1)^2 + 1 = 2 ≠ 0` and
`0^4 + (-1)^3 + 0^2 + 1 = 0`.  Both are pure integer arithmetic.
-/

theorem OMA.solution : OMA.R_mo_480766_R1.H1 := by
  unfold OMA.R_mo_480766_R1.H1
  norm_num
