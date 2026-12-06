import OMAStatements.S_mo_291705

-- Reduction mo-291705.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_291705_R1

open OMA.S_mo_291705

def H1 : Prop := ∀ k : ℕ × ℕ, Fintype.card (Vertex k) = height k * side k + side k

def H2 : Prop := ∀ k : ℕ × ℕ, (k.2 = 0 → (side k + 2)^2 = 2 * Fintype.card (Vertex k) + 4)

def H3 : Prop := ∀ k : ℕ × ℕ, (∀ e, (graph k).src e ≠ (graph k).dst e)

def H4 : Prop := ∀ k : ℕ × ℕ, (∀ e f, (graph k).joins e ((graph k).src f) ((graph k).dst f) → e = f) ∧ (∀ v, (graph k).valence v = 4) ∧ Function.Surjective (project (k := k)) ∧ (∀ x y : GridVertex k, project x = project y → x = y ∨ ∃ e, (cylinder k).joins e x y) ∧ (∀ e : Edge k, ∃ f, project ((cylinder k).src f) = (graph k).src e ∧
      project ((cylinder k).dst f) = (graph k).dst e) ∧ (∀ W : ℕ, (∃ hist, (graph k).Trace (Network.starting _) hist {univ} ∧
      ∀ P ∈ hist, ∀ A ∈ P, ((graph k).cut A).card ≤ W) ↔ side k + 2 ≤ W)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_291705.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_291705_R1
