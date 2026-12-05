import OMAStatements.S_mo_433431

-- Problem: multiplication by 2 is injective on Z but not on Z/2
-- Upstream: formal-conjectures statements/mo-433431.lean:0 (declaration OMA.S_mo_433431.main)
-- Credit: @User0000003 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
--
-- On `ℤ` doubling is injective and its image is exactly the kernel of reduction mod 2, while on the
-- two-element ring doubling collapses both elements to `0`.

theorem OMA.solution : type_of% @OMA.S_mo_433431.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b h
    linarith
  · intro x
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    constructor
    · intro h
      obtain ⟨c, hc⟩ := dvd_def.mp h
      exact ⟨c, hc⟩
    · rintro ⟨y, rfl⟩
      simp
  · intro h
    have h01 : (0 : ZMod 2) = 1 := h (by decide : 2 * (0 : ZMod 2) = 2 * 1)
    exact absurd h01 (by decide)
