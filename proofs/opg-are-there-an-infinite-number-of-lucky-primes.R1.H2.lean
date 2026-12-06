import OMAReductions.R_opg_are_there_an_infinite_number_of_lucky_primes_R1
import Mathlib

/-! # opg-are-there-an-infinite-number-of-lucky-primes.R1.H2

Step `H2` of the reduction `OMA.R_opg_are_there_an_infinite_number_of_lucky_primes_R1` is discharged by that
reduction's auxiliary lemma `transfer_is_proved`.
-/

open OMA.R_opg_are_there_an_infinite_number_of_lucky_primes_R1

theorem OMA.solution : OMA.R_opg_are_there_an_infinite_number_of_lucky_primes_R1.H2 := by
  exact transfer_is_proved
