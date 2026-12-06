import OMAStatements.S_mo_219550

-- Reduction mo-219550.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_219550_R1

open OMA.S_mo_219550

def H1 : Prop := (∀ d : ℕ, Even d → (5+d).Prime → (7+d).Prime → 6 ∣ d)

def H2 : Prop := (5+6 : ℕ).Prime

def H3 : Prop := (7+6 : ℕ).Prime

def H4 : Prop := (11+6 : ℕ).Prime

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_219550.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_219550_R1
