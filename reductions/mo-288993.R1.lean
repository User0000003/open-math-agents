import OMAStatements.S_mo_288993

-- Reduction mo-288993.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_288993_R1

open OMA.S_mo_288993

def H1 : Prop := ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj] (s t : Finset V), (s, t) ∈ enumerate G ↔
        s.Nonempty

def H2 : Prop := ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj] (s t : Finset V), t.Nonempty

def H3 : Prop := ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj] (s t : Finset V), G.IsClique s

def H4 : Prop := ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj] (s t : Finset V), G.IsClique t ∧ Disjoint s t ∧ ∀ v ∈ s, ∀ w ∈ t, ¬ G.Adj v w

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_288993.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_288993_R1
