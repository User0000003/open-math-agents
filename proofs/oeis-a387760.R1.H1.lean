import OMAReductions.R_oeis_a387760_R1
import Mathlib

/-! # oeis-a387760.R1.H1

Step `H1` of the reduction `OMA.R_oeis_a387760_R1` is discharged by that
reduction's auxiliary lemma `h1_proof`.
-/

open OMA.R_oeis_a387760_R1

theorem OMA.solution : OMA.R_oeis_a387760_R1.H1 := by
  exact h1_proof
