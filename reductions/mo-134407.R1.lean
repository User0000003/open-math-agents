import OMAStatements.S_mo_134407

-- Reduction mo-134407.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_134407_R1

open OMA.S_mo_134407

def H1 : Prop := -- Part 1: Strict convexity, unique supporting points, exposed boundary, and inradius bound
    -- for compact constant-width sets
    (∀ (S : Set Plane) (w : ℝ), HasConstantWidth S w →
      let K := convexHull ℝ S
      HasConstantWidth K w ∧
      Metric.diam K = w ∧
      IsStrictlyConvexBody K ∧
      (∀ u : Plane, ‖u‖ = 1 → ∃! x : Plane, x ∈ K ∧ inner ℝ x u = supportFn K u) ∧
      frontier K ⊆ S ∧
      (∃ c : Plane, Metric.closedBall c (w / 6) ⊆ K))

def H2 : Prop := -- Part 2: Automatic convexity of simply connected constant-width shapes
    (∀ (S : Set Plane) (w : ℝ), HasConstantWidth S w → SimplyConnectedSpace S →
      S = convexHull ℝ S ∧ IsStrictlyConvexBody S)

def H3 : Prop := -- Part 3: Two-tile contact lemma and uniform-area local finiteness (no upper width bound)
    (∀ (K₁ K₂ : Set Plane), IsStrictlyConvexBody K₁ → IsStrictlyConvexBody K₂ →
      Disjoint (interior K₁) (interior K₂) → (K₁ ∩ K₂).Subsingleton)

def H4 : Prop := (∀ (ι : Type) (K : ι → Set Plane) (ε ρ : ℝ),
      0 < ε → 0 < ρ →
      (∀ i, IsStrictlyConvexBody (K i)) →
      (∀ i, ENNReal.ofReal ε ≤ volume (K i)) →
      (∀ i, ρ ≤ roundness (K i)) →
      Pairwise (fun i j => Disjoint (interior (K i)) (interior (K j))) →
      ∀ (x₀ : Plane) (R : ℝ), 0 < R →
        {i : ι | (K i ∩ Metric.closedBall x₀ R).Nonempty}.Finite) ∧ -- Part 4: Main impossibility theorem (no uniform-area tiling by simply connected manholes)
    (¬ ∃ (ι : Type) (S : ι → Set Plane) (ε : ℝ),
      0 < ε ∧
      (∀ i, ∃ w : ℝ, HasConstantWidth (S i) w) ∧
      (∀ i, SimplyConnectedSpace (S i)) ∧
      (∀ i, ENNReal.ofReal ε ≤ volume (S i)) ∧
      (⋃ i, S i) = Set.univ ∧
      Pairwise (fun i j => Disjoint (interior (S i)) (interior (S j)))) ∧ -- Part 5a: Strictly convex generalization (uniform area and uniform roundness lower bounds)
    (¬ ∃ (ι : Type) (K : ι → Set Plane) (ε ρ : ℝ),
      0 < ε ∧ 0 < ρ ∧
      (∀ i, IsStrictlyConvexBody (K i)) ∧
      (∀ i, ENNReal.ofReal ε ≤ volume (K i)) ∧
      (∀ i, ρ ≤ roundness (K i)) ∧
      (⋃ i, K i) = Set.univ ∧
      Pairwise (fun i j => Disjoint (interior (K i)) (interior (K j)))) ∧ -- Part 5b: Sharpness witness — periodic regular hexagon tiling with exact roundness √3 / 2
    (IsCompact regHex ∧ Convex ℝ regHex ∧ SimplyConnectedSpace regHex ∧
      ENNReal.ofReal 1 ≤ volume regHex ∧
      minWidth regHex = 2 ∧
      maxWidth regHex = 4 / Real.sqrt 3 ∧
      roundness regHex = Real.sqrt 3 / 2 ∧
      (⋃ z : ℤ × ℤ, hexTile z) = Set.univ ∧
      Pairwise (fun z₁ z₂ => Disjoint (interior (hexTile z₁)) (interior (hexTile z₂))) ∧
      (∀ z : ℤ × ℤ, ENNReal.ofReal 1 ≤ volume (hexTile z)) ∧
      (∀ z : ℤ × ℤ, roundness (hexTile z) = Real.sqrt 3 / 2))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_134407.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_134407_R1
