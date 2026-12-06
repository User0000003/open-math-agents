import OMAStatements.S_mo_304514

-- Reduction mo-304514.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_304514_R1

open OMA.S_mo_304514

def H1 : Prop := ∀ (I J : Type) [Fintype I] [Fintype J] [DecidableEq J]
      (q : I → J), Function.Surjective q →
    (∀ v : I → ℂ, invariantCartan q v → ∀ i : I,
      orbitCartan q v (q i) = (∑ k : I, if q k = q i then (1 : ℂ) else 0) * v i)

def H2 : Prop := ∀ (I J : Type) [Fintype I] [Fintype J] [DecidableEq J]
      (q : I → J), (∀ w : J → ℂ, ∃! v : I → ℂ, invariantCartan q v ∧ orbitCartan q v = w)

def H3 : Prop := ∀ (I J : Type) [Fintype I] [Fintype J] [DecidableEq J]
      (q : I → J), (∀ (b : J → ℂ) (d : ℂ), ∃! a : I → ℂ,
      invariantCartan q a ∧
      ∀ (v : I → ℂ), invariantCartan q v → ∀ t : ℂ,
        evalWeight a v + d * t = evalWeight b (orbitCartan q v) + d * t)

def H4 : Prop := ∀ (I J : Type) [Fintype I] [Fintype J] [DecidableEq J]
      (q : I → J), (∀ b : J → ℂ, dominant (b ∘ q) ↔ dominant b) ∧ (∀ a : I → ℂ, dominant a →
      (invariantCartan q a ↔ ∃! b : J → ℂ, dominant b ∧ a = b ∘ q))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_304514.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_304514_R1
