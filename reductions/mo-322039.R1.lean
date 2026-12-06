import OMAStatements.S_mo_322039

-- Reduction mo-322039.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_322039_R1

open OMA.S_mo_322039

def H1 : Prop := ∀ (n d : ℕ) (g : Space (n+1) d) (hg : Function.Injective g)
    (i : Fin (n+1)), Convex ℝ (polytope g)

def H2 : Prop := ∀ (n d : ℕ) (g : Space (n+1) d) (hg : Function.Injective g)
    (i : Fin (n+1)), 0 < volume (assigned g i)

def H3 : Prop := ∀ (n d : ℕ) (g : Space (n+1) d) (hg : Function.Injective g)
    (i : Fin (n+1)), Measurable (density g i)

def H4 : Prop := ∀ (n d : ℕ) (g : Space (n+1) d) (hg : Function.Injective g)
    (i : Fin (n+1)), (∫⁻ x, density g i x) = 1 ∧ ∀ B : Set (Pt d), MeasurableSet B →
      volume (assigned g i ∩ {z | z i ∈ B}) =
        volume (assigned g i) * ∫⁻ x in B, density g i x

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_322039.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_322039_R1
