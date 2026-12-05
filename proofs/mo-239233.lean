import OMAStatements.S_mo_239233

-- Problem: a quadratic change of generator and its reduction mod 2
-- Upstream: formal-conjectures statements/mo-239233.lean:0 (declaration OMA.S_mo_239233.main)
-- Credit: @User0000003 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
--
-- If `r ^ 2 = 5` then `θ = (1 + r) / 2` satisfies `θ ^ 2 - θ - 1 = 0` and `r = 2θ - 1`; modulo 2
-- the remaining claims are finite checks over `ZMod 2`.

theorem OMA.solution : type_of% @OMA.S_mo_239233.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r hr
    constructor
    · nlinarith
    · ring
  · decide
  · decide
  · decide
