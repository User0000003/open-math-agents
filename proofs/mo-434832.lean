import OMAStatements.S_mo_434832

-- Problem: Asymptotics for a sum involving GCD and multiplicative order
-- Upstream: formal-conjectures statements/mo-434832.lean:0 (declaration OMA.S_mo_434832.main)
-- Credit: @User0000003 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
--
-- Reading: for `n = 0` the unit group of `ZMod 0` is `ℤˣ`, which is infinite, so `Nat.card` is `0`
-- and `Nat.totient 0 = 0`; the divisibility is then trivial.  For `n ≠ 0` the two cardinalities
-- agree (`ZMod.card_units_eq_totient`) and Lagrange's theorem for cyclic subgroups
-- (`orderOf_dvd_natCard`) finishes.

theorem OMA.solution : type_of% @OMA.S_mo_434832.main := by
  intro n a
  rcases eq_or_ne n 0 with h | h
  · subst h
    simp
  · haveI : NeZero n := ⟨h⟩
    rw [← ZMod.card_units_eq_totient n, ← Nat.card_eq_fintype_card]
    exact orderOf_dvd_natCard a
