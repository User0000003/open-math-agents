import OMAReductions.R_oeis_a361197_R1
import Mathlib

/-! # oeis-a361197.R1.H1

Step `H1` of the reduction `OMA.R_oeis_a361197_R1` is discharged by that
reduction's auxiliary lemma `all_finite_sieves`.
-/

open OMA.R_oeis_a361197_R1

theorem OMA.solution : OMA.R_oeis_a361197_R1.H1 := by
  exact all_finite_sieves
