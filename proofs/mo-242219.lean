import OMAStatements.S_mo_242219

-- Problem: monotone Boolean functions of two arguments
-- Upstream: formal-conjectures statements/mo-242219.lean:0 (declaration OMA.S_mo_242219.main)
-- Credit: @User0000003 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
--
-- There are only four Boolean inputs, so there are only sixteen Boolean functions of two arguments
-- and the monotone ones can be enumerated by the kernel.

theorem OMA.solution : type_of% @OMA.S_mo_242219.main := by
  decide
