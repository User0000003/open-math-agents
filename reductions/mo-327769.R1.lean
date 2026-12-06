import OMAStatements.S_mo_327769

-- Reduction mo-327769.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_327769_R1

open OMA.S_mo_327769

def H1 : Prop := ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj] [Fintype G.edgeSet], incidence G * (incidence G)ᵀ = G.degMatrix ℝ + G.adjMatrix ℝ

def H2 : Prop := ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj] [Fintype G.edgeSet], (incidence G)ᵀ * incidence G = lineMatrix G + 2 • (1 : Matrix G.edgeSet G.edgeSet ℝ)

def H3 : Prop := ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj] [Fintype G.edgeSet], totalMatrix G = Matrix.fromBlocks (G.adjMatrix ℝ) (incidence G) (incidence G)ᵀ
        ((incidence G)ᵀ * incidence G - 2 • (1 : Matrix G.edgeSet G.edgeSet ℝ))

def H4 : Prop := ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj] [Fintype G.edgeSet], (totalLaplacian G).rank = (G.lapMatrix ℝ).rank + Fintype.card G.edgeSet

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_327769.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_327769_R1
