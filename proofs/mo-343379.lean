import OMAStatements.S_mo_343379

-- Problem: bounded-indegree self-maps of a finite set with bound one
-- Upstream: formal-conjectures statements/mo-343379.lean:0 (declaration OMA.S_mo_343379.main)
-- Credit: @User0000003 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
--
-- A self-map of `Fin n` has every fibre of size at most one exactly when it is injective, and on a
-- finite type injective means bijective.

theorem OMA.solution : type_of% @OMA.S_mo_343379.main := by
  intro n f
  constructor
  · intro h
    have hinj : Function.Injective f := by
      intro a b hab
      exact Finset.card_le_one.mp (h (f b)) a (by simp [hab]) b (by simp)
    exact ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩
  · rintro ⟨hinj, -⟩ y
    refine Finset.card_le_one.mpr ?_
    intro a ha b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    exact hinj (ha.trans hb.symm)
