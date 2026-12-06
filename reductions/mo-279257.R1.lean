import OMAStatements.S_mo_279257

-- Reduction mo-279257.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_279257_R1

open OMA.S_mo_279257

def H1 : Prop := (∀ {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
      (P : Matrix V V ℝ) (π : V → ℝ), Chain P π →
      IsUnit (kernel P π) ∧
      (∀ j, IsHittingTime P j (fun i => hitting P π i j) ∧
        ∀ v : V → ℝ, IsHittingTime P j v → v = fun i => hitting P π i j) ∧
      (∀ i j, Tendsto (fun n => truncated P j n i) atTop (𝓝 (hitting P π i j))))

def H2 : Prop := (∀ {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] (c : V → V → ℝ),
      (∀ i j, 0 ≤ c i j) → (∀ i j, c i j = c j i) → (∀ i, 0 < mass c i) →
      OMA.MarkovFundamental.Irreducible (walkMatrix c) →
      ∀ (n : ℕ) (path : ℕ → V) (side : ℕ → Finset V),
      (∀ k < n, BridgeCut c (side k) (path k) (path (k+1)) ∧ path 0 ∈ side k ∧ path n ∉ side k) →
      let time := hitting (walkMatrix c) (invariantWeights c)
      time (path 0) (path n) + time (path n) (path 0) =
        totalMass c * ∑ k ∈ Finset.range n, (c (path k) (path (k+1)))⁻¹)

def H3 : Prop := (∀ {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V),
      G.IsTree → ∀ (c : V → V → ℝ), (∀ i j, 0 ≤ c i j) → (∀ i j, c i j = c j i) →
      (∀ i, 0 < mass c i) → (∀ i j, i ≠ j → (0 < c i j ↔ G.Adj i j)) →
      ∀ {x y : V} (p : G.Walk x y), p.IsPath →
      let time := hitting (walkMatrix c) (invariantWeights c)
      time x y + time y x = totalMass c * ∑ k ∈ Finset.range p.length,
        (c (p.getVert k) (p.getVert (k+1)))⁻¹)

def H4 : Prop := (∀ {V : Type*} [Fintype V] [DecidableEq V]
      (family : Finset (Finset V)) (w : Finset V → ℝ), Laminar family →
      (∀ A ∈ family, 0 < w A) → ∀ p q : V → ℝ,
      (∀ x, 0 ≤ p x) → (∀ y, 0 ≤ q y) → (∑ x, p x = 1) → (∑ y, q y = 1) →
      ∃ γ, Coupled p q γ ∧
        cost (cutMetric family w) γ = ∑ A ∈ family, w A * |(∑ x ∈ A, p x) - (∑ x ∈ A, q x)| ∧
        ∀ μ, Coupled p q μ → cost (cutMetric family w) γ ≤ cost (cutMetric family w) μ) ∧ (∀ {V : Type*} [Fintype V] [DecidableEq V]
      (family : Finset (Finset V)) (w : Finset V → ℝ), (∀ A ∈ family, 0 ≤ w A) →
      ∀ p q : V → ℝ,
      (∀ x y, cutPotential family w p q x - cutPotential family w p q y ≤ cutMetric family w x y) ∧
      (∑ x, (p x-q x) * cutPotential family w p q x) =
        ∑ A ∈ family, w A * |(∑ x ∈ A, p x) - (∑ x ∈ A, q x)|) ∧ (∀ {V : Type*} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V), G.IsTree → ∀ (r : V) (c : V → V → ℝ),
      (∀ i j, 0 ≤ c i j) → ∀ (hsym : ∀ i j, c i j = c j i),
      (∀ i, 0 < mass c i) →
      (∀ i j, i ≠ j → (0 < c i j ↔ G.Adj i j)) → ∀ p q : V → ℝ,
      (∀ x, 0 ≤ p x) → (∀ y, 0 ≤ q y) → (∑ x, p x = 1) → (∑ y, q y = 1) →
      ∃ γ, Coupled p q γ ∧
        cost (commuteCost c) γ = treeOTValue G r c hsym p q ∧
        ∀ μ, Coupled p q μ → cost (commuteCost c) γ ≤ cost (commuteCost c) μ) ∧ (∀ {V : Type*} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V), G.IsTree → ∀ (r : V) (c : V → V → ℝ),
      (∀ i j, 0 ≤ c i j) → ∀ (hsym : ∀ i j, c i j = c j i),
      (∀ i, 0 < mass c i) → (∀ i j, i ≠ j → (0 < c i j ↔ G.Adj i j)) → ∀ p q : V → ℝ,
      let φ := cutPotential (treeCutFamily G r) (treeFamilyWeight G r c hsym) p q
      (∀ x y, φ x - φ y ≤ commuteCost c x y) ∧
        (∑ x, (p x - q x) * φ x) = treeOTValue G r c hsym p q)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_279257.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_279257_R1
