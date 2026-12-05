import OMAStatements.S_mo_218929

-- Problem: counting the affine conic y^2 = x^2 + 4x + 1 over ZMod 5
-- Upstream: formal-conjectures statements/mo-218929.lean:0 (declaration OMA.S_mo_218929.main)
-- Credit: @User0000003 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
--
-- The ambient type `ZMod 5 × ZMod 5` has 25 elements and the condition is decidable, so the card is
-- a finite computation: four of the 25 points lie on this conic.

theorem OMA.solution : type_of% @OMA.S_mo_218929.main := by
  decide
