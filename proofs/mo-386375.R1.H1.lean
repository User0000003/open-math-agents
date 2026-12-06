import OMAReductions.R_mo_386375_R1
import Mathlib

/-! # mo-386375.R1.H1

The hypothesis `H1` of the reduction `OMA.R_mo_386375_R1` is discharged by the
reduction's own auxiliary lemma `pad_allocation`, so the step closes immediately.
-/

open OMA.R_mo_386375_R1

theorem OMA.solution : OMA.R_mo_386375_R1.H1 := by
  exact pad_allocation
