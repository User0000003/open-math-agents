import OMAStatements.S_mo_278672

-- Reduction mo-278672.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_278672_R1

open OMA.S_mo_278672

def H1 : Prop := (∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.IsBipartite ↔
      ∀ A : Mat n, pattern G A → ¬A.IsSymm → oddDiagonal A)

def H2 : Prop := (∀ (n : ℕ) (G : SimpleGraph (Fin n)) (A : Mat n), G.IsBipartite →
      pattern G A → reflected (numRange A))

def H3 : Prop := (pattern ⊤ exampleA ∧ ¬exampleA.IsSymm ∧
      (∀ i j, exampleA i j≠0 ↔ exampleA j.rev i.rev≠0) ∧
      (∃ B : Mat 3, pattern ⊤ B ∧ ¬B.IsSymm ∧ ¬oddDiagonal B))

def H4 : Prop := oddDiagonal exampleA ∧ (4:ℂ)∈numRange exampleA ∧ (-4:ℂ)∉numRange exampleA

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_278672.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_278672_R1
