import OMAStatements.S_mo_331697

-- Reduction mo-331697.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_331697_R1

open OMA.S_mo_331697

def H1 : Prop := Function.Bijective dualVertex

def H2 : Prop := Function.Bijective dualEdge

def H3 : Prop := Function.Bijective dualFace

def H4 : Prop := Function.Bijective dualCell ∧ (∀ v e, vertexEdge v e ↔ faceCell (dualEdge e) (dualVertex v)) ∧ (∀ e f, edgeFace e f ↔ edgeFace (dualFace f) (dualEdge e)) ∧ (∀ f c, faceCell f c ↔ vertexEdge (dualCell c) (dualFace f)) ∧ Function.Injective (fun p : Flag ↦ (flagEdge p, flagFace p)) ∧ (∀ e f, edgeFace e f ↔ ∃ p : Flag, flagEdge p = e ∧ flagFace p = f) ∧ Nat.card Vertex = 54 ∧ Nat.card Edge = 108 ∧ Nat.card Face = 108 ∧ Nat.card Cell = 54 ∧ Nat.card Flag = 540 ∧ (Nat.card Edge : ℚ) / Nat.card Vertex = 2 ∧ (Nat.card Face : ℚ) / Nat.card Cell = 2 ∧ (Nat.card Flag : ℚ) / Nat.card Edge = 5 ∧ (Nat.card Flag : ℚ) / Nat.card Face = 5 ∧ (Nat.card Flag : ℚ) / Nat.card Vertex = 10 ∧ (Nat.card Flag : ℚ) / Nat.card Cell = 10 ∧ (Nat.card Flag : ℚ) / Nat.card Vertex < 12

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_331697.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_331697_R1
