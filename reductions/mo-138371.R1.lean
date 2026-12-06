import OMAStatements.S_mo_138371

-- Reduction mo-138371.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_138371_R1

open OMA.S_mo_138371

def H1 : Prop := (∀ (V : Type) [Fintype V] [DecidableEq V] (a : V → V → ℝ) (u : V),
      allMass a = connectedTotal a + ∑ S : Finset V, if u ∈ S ∧ S ≠ univ then
        connectedTotal (restrictMatrix a S) * allMass (restrictMatrix a Sᶜ) else 0)

def H2 : Prop := ∀ (n : ℕ) (a : Vertex n → Vertex n → ℝ), (∀ i j, 0 ≤ a i j) →
      (∀ i, ∑ j, a i j = 1) →
      ((∀ f, 0 ≤ mass a f) ∧ (∑ f : Vertex n → Vertex n, mass a f) = 1)

def H3 : Prop := (∀ P : Setoid (Vertex n),
        (∑ f : Vertex n → Vertex n, if component f = P then mass a f else 0) =
        ∑ Q ∈ Iic P, IncidenceAlgebra.mu ℝ Q P * internalMass a Q)

def H4 : Prop := (∀ u v : Vertex n, pairProbability a u v = ∑ S : Finset (Vertex n),
        if v ∈ S ∧ u ∈ S then
          connectedTotal (restrictMatrix a S) * allMass (restrictMatrix a Sᶜ) else 0)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_138371.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_138371_R1
