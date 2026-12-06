import OMAStatements.S_mo_164083

-- Reduction mo-164083.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_164083_R1

open OMA.S_mo_164083

def H1 : Prop := ∀ (n : ℕ) (F : Rows n), IsKernel F →
    IsKernel (project F)

def H2 : Prop := ∀ (n : ℕ) (F : Rows n), StochMonotone (project F)

def H3 : Prop := ∀ (n : ℕ) (F : Rows n), ∀ ε : ℝ, 0 ≤ ε →
        ((∀ i j t, i ≤ j → F j t - F i t ≤ 2 * ε) ↔ Within F (project F) ε)

def H4 : Prop := ∀ (n : ℕ) (F : Rows n), (∀ G : Rows n, IsKernel G → StochMonotone G → Within F G ε → Within F (project F) ε)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_164083.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_164083_R1
