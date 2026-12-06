import OMAReductions.R_oeis_a370206_R1
import Mathlib

/-! # oeis-a370206.R1.H2

Step `H2` of the reduction `OMA.R_oeis_a370206_R1` is discharged by that
reduction's auxiliary lemma `diagonal_iff_prime_shape`.
-/

open OMA.R_oeis_a370206_R1

theorem OMA.solution : OMA.R_oeis_a370206_R1.H2 := by
  exact diagonal_iff_prime_shape
