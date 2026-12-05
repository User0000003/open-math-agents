import OMAStatements.S_mo_228713

-- Problem: doubling-invariant functions on ZMod 5
-- Upstream: formal-conjectures statements/mo-228713.lean:0 (declaration OMA.S_mo_228713.main)
-- Credit: @User0000003 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
--
-- Multiplication by `2` cycles through `1, 2, 4, 3`, so invariance under doubling identifies the
-- four nonzero values of `f`, and `0` is excluded by hypothesis.

theorem OMA.solution : type_of% @OMA.S_mo_228713.main := by
  intro f h x hx
  have e24 : (2 : ZMod 5) * 2 = 4 := by decide
  have e48 : (2 : ZMod 5) * 4 = 3 := by decide
  have h2 : f 2 = f 1 := by simpa using h 1
  have h4 : f 4 = f 2 := by rw [← e24]; exact h 2
  have h3 : f 3 = f 4 := by rw [← e48]; exact h 4
  fin_cases x
  · exact absurd rfl hx
  · rfl
  · exact h2
  · exact h3.trans (h4.trans h2)
  · exact h4.trans h2
