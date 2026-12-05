import OMAStatements.S_mo_343127

-- Problem: the order-two automorphism (x,y) |-> (x+y,y) of (Z/2)^2
-- Upstream: formal-conjectures statements/mo-343127.lean:0 (declaration OMA.S_mo_343127.main)
-- Credit: @User0000003 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
--
-- Every quantified variable ranges over the four elements of `(ZMod 2)²`, so the conjunction is a
-- finite check that the kernel performs.

theorem OMA.solution : type_of% @OMA.S_mo_343127.main := by
  decide
