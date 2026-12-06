import OMAStatements.S_mo_334613

-- Reduction mo-334613.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_334613_R1

open OMA.S_mo_334613

def H1 : Prop := (∀ n (root : Fin n) (w : Fin n → Fin n → ℝ), (∀ x y, w x y = w y x) →
      ∃ T, Prim w root Finset.univ T ∧ MST w T)

def H2 : Prop := (∀ n (_root : Fin n) (w : Fin n → Fin n → ℝ), (∀ x y, w x y = w y x) →
      ∀ k (N : Fin n → Finset (Fin n)), Nearest w k N → n / 2 ≤ k →
      ∃ T, MST w T ∧ ∀ e ∈ T, Kept N e.1 e.2)

def H3 : Prop := (∀ k l r, k < l → k < r → Function.Injective (@line l r) ∧
      ∀ N : TwoClouds l r → Finset (TwoClouds l r), Nearest lineWeight k N →
      ¬∃ E : Finset (TwoClouds l r × TwoClouds l r), Spans E ∧ ∀ e ∈ E, Kept N e.1 e.2)

def H4 : Prop := (MST Fourteen.w (Fourteen.path 13) ∧
      (∀ v : Fourteen.V, (Finset.univ.filter (fun u : Fourteen.V =>
        (v,u) ∈ Fourteen.path 13 ∨ (u,v) ∈ Fourteen.path 13)).card ≤ 2) ∧
      Nearest Fourteen.d 6 Fourteen.six ∧
      ¬∃ E : Finset (Fourteen.V × Fourteen.V), Spans E ∧ ∀ e ∈ E, Kept Fourteen.six e.1 e.2)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_334613.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_334613_R1
