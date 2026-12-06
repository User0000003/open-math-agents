import OMAStatements.S_mo_296239

-- Reduction mo-296239.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_296239_R1

open OMA.S_mo_296239

def H1 : Prop := ∀ (V : Type) [DecidableEq V] (G : SimpleGraph V) [G.LocallyFinite], (∀ (t : ℕ) (S : Finset V) (v : V), (pgf G t S v).eval 1 = 1 ∧
      (pgf G t S v).derivative.eval 1 = visits G t S v)

def H2 : Prop := ∀ (V : Type) [DecidableEq V] (G : SimpleGraph V) [G.LocallyFinite], (∀ v : V, (⨆ t : ℕ, ENNReal.ofReal ((pgf G t {v} v).derivative.eval 1)) =
      ∑' k : ℕ, ENNReal.ofReal (survival G k {v} v))

def H3 : Prop := ∀ (V : Type) [DecidableEq V] (G : SimpleGraph V) [G.LocallyFinite], ∀ [Fintype V], ∀ t, Fintype.card V ≤ t →
      (∀ v, (pgf G t {v} v).derivative.eval 1 = visits G (Fintype.card V) {v} v)

def H4 : Prop := ∀ (V : Type) [DecidableEq V] (G : SimpleGraph V) [G.LocallyFinite], (C (Fintype.card V : ℝ)⁻¹ * ∑ v, pgf G t {v} v).derivative.eval 1 =
        (Fintype.card V : ℝ)⁻¹ * ∑ v, visits G (Fintype.card V) {v} v

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_296239.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_296239_R1
