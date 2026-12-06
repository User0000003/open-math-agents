import OMAStatements.S_mo_327435

-- Reduction mo-327435.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_327435_R1

open OMA.S_mo_327435

def H1 : Prop := Infinite ℤ

def H2 : Prop := Valid shift

def H3 : Prop := (∀ z : ℤ, ∃ w, act shift 0 w = z)

def H4 : Prop := (∀ u v : Word, code u = code v ↔ expn u = expn v) ∧ (∀ w, ∃ t ≤ 2*w.length+2, ∃ o, tick^[t] (.scan w true []) = .done o ∧ o.length = code w) ∧ (∀ u v : Word, (∀ (X : Type) (A : Alg X), Valid A → ∀ x, act A x u = act A x v) ↔ expn u = expn v) ∧ (∀ (X : Type) (A : Alg X), Valid A ↔ ∀ u v, expn u = expn v → ∀ x, act A x u = act A x v) ∧ (∀ (i j : ℕ) (u v : Word), (∀ (X : Type) (A : Alg X), Valid A → ∀ a : ℕ → X, act A (a i) u = act A (a j) v) ↔ i = j ∧ expn u = expn v)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_327435.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_327435_R1
