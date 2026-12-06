import OMAStatements.S_mo_150548

-- Reduction mo-150548.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_150548_R1

open OMA.S_mo_150548

def H1 : Prop := ∀ {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W], (∀ (K : Finset (Finset V)) (L : Finset (Finset W)) (M : List (Finset V)),
      DownwardClosed L → (∀ s ∈ M, s ∈ K) →
      (∀ s ∈ K, ∃ t ∈ M, s ⊆ t) → ∀ (S : Finset V) (x : V → W),
        val (M.map (faceFactor L)) x = (if Valid K L x then 1 else 0) ∧
        (∀ f ∈ M.map (faceFactor L), IsLocal f) ∧
        total Sᶜ (M.map (faceFactor L)) x = completions K L S x)

def H2 : Prop := ∀ {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W], (∀ (K : Finset (Finset V)) (L : Finset (Finset W)) (S : Finset V) (i : V)
        (x : V → W), i ∉ S →
      (∑ z : W, completions K L (insert i S) (Function.update x i z)) = completions K L S x)

def H3 : Prop := ∀ {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W], (∀ (K : Finset (Finset V)) (L : Finset (Finset W)) (N : ℕ)
        (S : ℕ → Finset V) (x : V → W), S 0 = ∅ → S N = Finset.univ →
      0 < completions K L ∅ x →
      (∏ k ∈ Finset.range N, (completions K L (S (k+1)) x : ℚ) /
          completions K L (S k) x) =
        if Valid K L x then 1 / (completions K L ∅ x : ℚ) else 0)

def H4 : Prop := ∀ {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W], (∀ (K : Finset (Finset V)), 0 < completions K K ∅ (id : V → V)) ∧ (∀ (F : List (Factor V W)) (i : V), (∀ f ∈ F, IsLocal f) →
      IsLocal (eliminate F i) ∧ ∀ x,
        val (eliminate F i :: outside F i) x = ∑ z : W, val F (Function.update x i z)) ∧ (∀ (F : List (Factor V W)) (is : List V) (x : V → W), is.Nodup →
      (∀ f ∈ F, IsLocal f) → val (eliminateAll is F) x = total is.toFinset F x) ∧ (∀ (f : Factor V W), IsLocal f →
      Fintype.card (f.scope → W) = Fintype.card W ^ f.scope.card ∧
      ∀ w x, fromTable f w (fun i ↦ x i) = f.value x)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_150548.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_150548_R1
