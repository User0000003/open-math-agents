import OMAStatements.S_mo_339557

-- Reduction mo-339557.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_339557_R1

open OMA.S_mo_339557

def H1 : Prop := (∀ x y : Point, (objective x - objective y) ^ 2 ≤ sqDistance x y)

def H2 : Prop := (∀ x h : Point, objective (x.1 + h.1, x.2 + h.2) - objective x = dot (-1, 0) h)

def H3 : Prop := (∀ steps : ℕ → ℝ, (∀ t, 0 < steps t) →
      ∃ iterates normals : ℕ → Point,
        iterates 0 = (0, 0) ∧
        (∀ t, SeparatingProjection (normals t) (advance (steps t) (iterates t)) (iterates (t + 1))) ∧
        (∀ t, (iterates t).1 + steps t / 2 ≤ (iterates (t + 1)).1) ∧
        (Tendsto (fun t => ∑ j ∈ Finset.range t, steps j) atTop atTop →
          Tendsto (fun t => (iterates t).1) atTop atTop))

def H4 : Prop := (∃ oracle : Point → Point, ∃ (steps : ℕ → ℝ) (iterates : ℕ → Point),
      (∀ z : Point, z ≠ (0, 0) → 0 < dot (oracle z) z) ∧
      iterates 0 = (0, 0) ∧
      (∀ t, 0 < steps t) ∧ Tendsto steps atTop (nhds 0) ∧
      (∀ t, let z := advance (steps t) (iterates t)
        SeparatingProjection (oracle z) z (iterates (t + 1))) ∧
      Tendsto (fun t => (iterates t).1) atTop atTop)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_339557.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_339557_R1
