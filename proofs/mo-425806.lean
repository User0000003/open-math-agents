import OMAStatements.S_mo_425806

-- Problem: Latin squares of order two
-- Upstream: formal-conjectures statements/mo-425806.lean:0 (declaration OMA.S_mo_425806.main)
-- Credit: @User0000003 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
--
-- There are only `2 ^ 4 = 16` functions `Fin 2 → Fin 2 → Fin 2`, and `Latin2` is decidable by
-- construction, so the count is a finite computation the kernel performs directly.

theorem OMA.solution : type_of% @OMA.S_mo_425806.main := by
  decide
