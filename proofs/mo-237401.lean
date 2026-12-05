import OMAStatements.S_mo_237401

-- Problem: the nonempty matchings of the 2x2 grid
-- Upstream: formal-conjectures statements/mo-237401.lean:0 (declaration OMA.S_mo_237401.main)
-- Credit: @User0000003 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
--
-- The grid has four vertices, hence sixteen subsets of edges, and the library already supplies a
-- decidable instance for `valid`, so the six matchings are found by the kernel.

theorem OMA.solution : type_of% @OMA.S_mo_237401.main := by
  decide
