import OMAStatements.S_mo_423566

-- Problem: counting singular 2x2 matrices over the two-element field
-- Upstream: formal-conjectures statements/mo-423566.lean:0 (declaration OMA.S_mo_423566.main)
-- Credit: @User0000003 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
--
-- `Matrix (Fin 2) (Fin 2) (ZMod 2)` has 16 elements and the filter is decidable, so the count is a
-- finite computation the kernel performs: 10 of the 16 matrices have zero determinant.

theorem OMA.solution : type_of% @OMA.S_mo_423566.main := by
  decide
