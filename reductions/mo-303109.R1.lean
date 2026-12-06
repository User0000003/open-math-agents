import OMAStatements.S_mo_303109

-- Reduction mo-303109.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_303109_R1

open OMA.S_mo_303109

def H1 : Prop := (∀ (n : ℕ) (U : Set (Fin n → ℝ))
        (A : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ),
      IsOpen U →
      ContinuousOn A U →
      (∀ x ∈ U, ∀ v : Fin n → ℝ, v ≠ 0 →
        0 < ∑ i : Fin n, v i * ((A x).mulVec v) i) →
      ∀ K : Set (Fin n → ℝ), K ⊆ U → IsCompact K →
        ∃ c C : ℝ,
          0 < c ∧ c ≤ C ∧
            ∀ x ∈ K, ∀ v : Fin n → ℝ,
              c * (∑ i : Fin n, v i * v i) ≤
                ∑ i : Fin n, v i * ((A x).mulVec v) i ∧
              (∑ i : Fin n, v i * ((A x).mulVec v) i) ≤
                C * (∑ i : Fin n, v i * v i))

def H2 : Prop := (∀ (n : ℕ) (U : Set (Fin n → ℝ))
        (A : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ),
      IsOpen U →
      ContinuousOn A U →
      (∀ K : Set (Fin n → ℝ), K ⊆ U → IsCompact K →
        ∃ c C : ℝ,
          0 < c ∧ c ≤ C ∧
            ∀ x ∈ K, ∀ v : Fin n → ℝ,
              c * (∑ i : Fin n, v i * v i) ≤
                ∑ i : Fin n, v i * ((A x).mulVec v) i ∧
              (∑ i : Fin n, v i * ((A x).mulVec v) i) ≤
                C * (∑ i : Fin n, v i * v i)) →
      ∀ x ∈ U, ∀ v : Fin n → ℝ, v ≠ 0 →
        0 < ∑ i : Fin n, v i * ((A x).mulVec v) i)

def H3 : Prop := (∀ (n : ℕ) (U : Set (Fin n → ℝ))
        (A : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
        (lam : (Fin n → ℝ) → ℝ),
      IsOpen U →
      ContinuousOn A U →
      ContinuousOn lam U →
      (∀ x ∈ U, 0 < lam x) →
      (∀ x ∈ U, ∀ v : Fin n → ℝ,
        lam x * (∑ i : Fin n, v i * v i) ≤
          ∑ i : Fin n, v i * ((A x).mulVec v) i) →
      ∀ K : Set (Fin n → ℝ), K ⊆ U → IsCompact K →
        ∃ c C : ℝ,
          0 < c ∧ c ≤ C ∧
            ∀ x ∈ K, ∀ v : Fin n → ℝ,
              c * (∑ i : Fin n, v i * v i) ≤
                ∑ i : Fin n, v i * ((A x).mulVec v) i ∧
              (∑ i : Fin n, v i * ((A x).mulVec v) i) ≤
                C * (∑ i : Fin n, v i * v i))

def H4 : Prop := (ContinuousOn (fun x : ℝ => Matrix.diagonal (fun _ : Fin 1 => x))
        (Set.Ioo (0 : ℝ) 1) ∧
      (∀ x ∈ Set.Ioo (0 : ℝ) 1, ∀ v : Fin 1 → ℝ, v ≠ 0 →
        0 < ∑ i : Fin 1, v i *
          ((Matrix.diagonal (fun _ : Fin 1 => x)).mulVec v) i) ∧
      ¬ ∃ c : ℝ,
        0 < c ∧
          ∀ x ∈ Set.Ioo (0 : ℝ) 1, ∀ v : Fin 1 → ℝ,
            c * (∑ i : Fin 1, v i * v i) ≤
              ∑ i : Fin 1, v i *
                ((Matrix.diagonal (fun _ : Fin 1 => x)).mulVec v) i)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_303109.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_303109_R1
