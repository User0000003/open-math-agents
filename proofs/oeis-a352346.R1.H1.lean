import OMAReductions.R_oeis_a352346_R1
import Mathlib

/-! # oeis-a352346.R1.H1

Step `H1` of the reduction `OMA.R_oeis_a352346_R1` is discharged by that
reduction's auxiliary lemma `odd_lifts_proved`.
-/

open OMA.R_oeis_a352346_R1

theorem OMA.solution : OMA.R_oeis_a352346_R1.H1 := by
  exact odd_lifts_proved
