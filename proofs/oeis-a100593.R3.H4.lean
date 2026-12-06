import OMAReductions.R_oeis_a100593_R3
import Mathlib

/-! The reduction already contains a proof `h4_true` of `H4` (33 is not a sum of two
semiprimes), checked by a finite case analysis, so the step is immediate. -/

theorem OMA.solution : OMA.R_oeis_a100593_R3.H4 := OMA.R_oeis_a100593_R3.h4_true
