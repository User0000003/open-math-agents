import OMAStatements.S_mo_302389

-- Reduction mo-302389.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_302389_R1

open OMA.S_mo_302389

def H1 : Prop := ∀ R r : ℝ, 0 < r → r < R →
    IsCompact (body R r)

def H2 : Prop := ∀ R r : ℝ, Convex ℝ (body R r)

def H3 : Prop := ∀ R r : ℝ, (interior (body R r)).Nonempty

def H4 : Prop := ∀ R r : ℝ, ∀ B : Set (ℝ × ℂ), IsCompact B → Convex ℝ B →
      (interior B).Nonempty → B ⊆ torus R r →
        MeasureTheory.volume B ≤ MeasureTheory.volume (body R r)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_302389.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_302389_R1
