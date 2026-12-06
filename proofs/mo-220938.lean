import OMAStatements.S_mo_220938
import Mathlib

/-!
The Catalan number and the central binomial coefficient: (n+1) * catalan n = choose (2n) n.
-/

theorem OMA.solution : type_of% @OMA.S_mo_220938.main := by
  intro n
  have h := succ_mul_catalan_eq_centralBinom n
  rw [Nat.centralBinom_eq_two_mul_choose] at h
  exact_mod_cast h
