import OMAStatements.S_mo_221383

-- Reduction mo-221383.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_221383_R1

open OMA.S_mo_221383

def H1 : Prop := (∀ {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
      (F : A → B) (J : B → ℝ) (u : A),
      (∀ s : Set A, s ∈ nhds u → F '' s ∈ nhds (F u)) →
      {v | J (F v) ≤ J (F u)} ∈ nhds u → {z | J z ≤ J (F u)} ∈ nhds (F u))

def H2 : Prop := (∀ u : ℝ → ℝ, Continuous u → ∀ t : ℝ,
      HasDerivAt (position u) (u t) t ∧
      HasDerivAt (altitude u) (climb (position u t)) t)

def H3 : Prop := (∀ x0 y0 X Y : ℝ, ∃ a b : ℝ, endpointFrom x0 y0 (affineControl a b) = (X, Y))

def H4 : Prop := (∀ x y : ℝ, objective x y ≤ 1 ∧ (objective x y = 1 ↔ x = 0 ∧ y = -1)) ∧ (∀ x y r : ℝ, ¬ (x = 0 ∧ y = -1) → 0 ≤ r → r < 1 →
      objective x y < objective (r * x) (r * (y + 1) - 1)) ∧ (objective (endpoint (fun _ => 0)).1 (endpoint (fun _ => 0)).2 = 1 / 2) ∧ (∀ u : ℝ → ℝ, Continuous u → (∀ t ∈ Set.Icc 0 1, -1 ≤ u t) →
      objective (endpoint u).1 (endpoint u).2 ≤ objective (endpoint (fun _ => 0)).1 (endpoint (fun _ => 0)).2)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_221383.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_221383_R1
