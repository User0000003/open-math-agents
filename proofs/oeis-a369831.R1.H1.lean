import OMAReductions.R_oeis_a369831_R1
import Mathlib

/-! # oeis-a369831.R1.H1

Step `H1` of the reduction `OMA.R_oeis_a369831_R1` is discharged by that
reduction's auxiliary lemma `exceptional_four`.
-/

open OMA.R_oeis_a369831_R1

theorem OMA.solution : OMA.R_oeis_a369831_R1.H1 := by
  exact exceptional_four
