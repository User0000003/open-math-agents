import OMAStatements.S_mo_457010

-- Problem: a quadratic Gauss sum identity over ZMod 5
-- Upstream: formal-conjectures statements/mo-457010.lean:0 (declaration OMA.S_mo_457010.main)
-- Credit: @User0000003 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
--
-- Only the five values of `x` occur, and for each of them the finite sum over `Finset.range 5`
-- reduces to the claimed polynomial, so the statement is decidable.

theorem OMA.solution : type_of% @OMA.S_mo_457010.main := by
  decide
