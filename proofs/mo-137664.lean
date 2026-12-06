import OMAStatements.S_mo_137664
import Mathlib

/-!
Fibonacci commutes with gcd: fib (gcd m n) = gcd (fib m) (fib n).
-/

theorem OMA.solution : type_of% @OMA.S_mo_137664.main := by
  exact fun m n => Nat.fib_gcd m n
