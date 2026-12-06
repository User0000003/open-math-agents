import OMAStatements.S_mo_297911

-- Reduction mo-297911.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_297911_R1

open OMA.S_mo_297911

def H1 : Prop := (∀ (d m : ℕ) (p : Fin (m+1) → Vertex d), Function.Injective p →
    (Simple p ↔ Function.Injective (edgeFaces p)))

def H2 : Prop := (∀ (d m : ℕ) (p : Fin (m+1) → Vertex d), Function.Injective p → Simple p →
    ∀ t : ℕ, euclideanLength p ≤ budget d t)

def H3 : Prop := (∀ (d n : ℕ) (x : Vertex d),
    (∀ w, bestTail n x = some w → legalTail n x w ∧
      ∀ v, legalTail n x v → tailLength x v ≤ tailLength x w) ∧
    (bestTail n x = none ↔ ¬ ∃ v, legalTail n x v))

def H4 : Prop := (∀ d : ℕ, ∃ p : Fin ((2^d-1)+1) → Vertex d, Function.Injective p ∧ Simple p ∧
    (∀ k : ℕ, 0 < k → (Finset.univ.filter (fun i => dim (edgeFaces p i)=k)).card = d.choose k) ∧
    euclideanLength p = ∑ k ∈ Finset.range (d+1), (d.choose k:ℝ)*Real.sqrt k) ∧ attained 5 (Real.sqrt 5 + 20 + 20*Real.sqrt 3) ∧ attained 6 (Real.sqrt 6 + 12*Real.sqrt 5 + 100) ∧ attained 7 (Real.sqrt 7 + 14*Real.sqrt 6 + 84*Real.sqrt 5 + 56) ∧ attained 8 (Real.sqrt 8 + 16*Real.sqrt 7 + 112*Real.sqrt 6 + 126*Real.sqrt 5) ∧ attained 9 (3 + 18*Real.sqrt 8 + 144*Real.sqrt 7 + 348*Real.sqrt 6)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_297911.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_297911_R1
