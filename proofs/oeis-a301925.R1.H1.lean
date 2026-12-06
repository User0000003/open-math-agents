import OMAReductions.R_oeis_a301925_R1
import Mathlib

/-! # oeis-a301925.R1.H1

Step `H1` of the reduction `OMA.R_oeis_a301925_R1` is discharged by that
reduction's auxiliary lemma `compositeInterior`.
-/

open OMA.R_oeis_a301925_R1

theorem OMA.solution : OMA.R_oeis_a301925_R1.H1 := by
  exact compositeInterior
