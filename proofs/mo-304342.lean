import OMAStatements.S_mo_304342
import Mathlib

/-!
# The kernel of the coordinate-selecting matrix

For `A : Matrix (Fin 4) (Fin 6) ℝ` with `A i j = 1` iff `j.val = i.val`, the matrix-vector
product `A.mulVec x` is the vector of the first four coordinates of `x`. Hence its real kernel
consists exactly of the vectors whose first four coordinates vanish.
-/

theorem OMA.solution : type_of% @OMA.S_mo_304342.main := by
  intro x
  have hA : ∀ (y : Fin 6 → ℝ) (i : Fin 4),
      OMA.S_mo_304342.A.mulVec y i = y (i.castLT (by have := i.isLt; omega)) := by
    intro y i
    simp only [Matrix.mulVec, dotProduct, OMA.S_mo_304342.A]
    rw [Finset.sum_eq_single (i.castLT (by have := i.isLt; omega))]
    · simp
    · intro j _ hj
      have hne : ¬ (j.val = i.val) := by
        intro h
        exact hj (Fin.ext (by simpa using h))
      simp [hne]
    · intro hi
      simp at hi
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_⟩
    · have h0 := congrFun h (0 : Fin 4)
      rw [hA x (0 : Fin 4)] at h0
      exact h0
    · have h1 := congrFun h (1 : Fin 4)
      rw [hA x (1 : Fin 4)] at h1
      exact h1
    · have h2 := congrFun h (2 : Fin 4)
      rw [hA x (2 : Fin 4)] at h2
      exact h2
    · have h3 := congrFun h (3 : Fin 4)
      rw [hA x (3 : Fin 4)] at h3
      exact h3
  · rintro ⟨h0, h1, h2, h3⟩
    funext i
    have hi := hA x i
    fin_cases i
    · simpa using hi.trans h0
    · simpa using hi.trans h1
    · simpa using hi.trans h2
    · simpa using hi.trans h3
