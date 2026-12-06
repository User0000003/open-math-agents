import OMAStatements.S_mo_262823

-- Reduction mo-262823.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_262823_R1

open OMA.S_mo_262823

def H1 : Prop := IsUnit (⟨1, 1⟩ : Zsqrtd 2)

def H2 : Prop := IsUnit (⟨1, -1⟩ : Zsqrtd 2)

def H3 : Prop := ∀ u v : (Zsqrtd 2)ˣ, (u : Zsqrtd 2) = ⟨1, 1⟩ → (v : Zsqrtd 2) = ⟨1, -1⟩ →
        Subgroup.zpowers u ≠ Subgroup.zpowers v

def H4 : Prop := Subgroup.closure {-1, u} = Subgroup.closure {-1, v}

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_262823.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_262823_R1
