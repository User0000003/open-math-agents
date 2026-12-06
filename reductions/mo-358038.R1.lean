import OMAStatements.S_mo_358038

-- Reduction mo-358038.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_358038_R1

open OMA.S_mo_358038

def H1 : Prop := (∀ t ∈ Set.Icc (-1 : ℝ) 1, (symmetricMatrix 1 t).PosSemidef)

def H2 : Prop := ConvexOn ℝ (Set.Icc (-1 : ℝ) 1) (fun t ↦ Real.log (symmetricMatrix 1 t).permanent)

def H3 : Prop := (∀ t ∈ Set.Ici (1 : ℝ), (symmetricMatrix t 1).PosSemidef)

def H4 : Prop := ConcaveOn ℝ (Set.Ici (1 : ℝ)) (fun t ↦ Real.log (symmetricMatrix t 1).permanent)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_358038.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_358038_R1
