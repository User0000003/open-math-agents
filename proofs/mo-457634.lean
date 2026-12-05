import OMAStatements.S_mo_457634
import Mathlib

/-!
The claim is refuted by a vector of `E8` in the ball of radius `√10` with a single negative
coordinate: `(-1/2, 1/2, 1/2, 1/2, 1/2, 1/2, 1/2, 3/2)` has all coordinates in `ℤ + 1/2`,
coordinate sum `4`, squared norm `4 ≤ 10`, and exactly one negative entry.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_457634.main) := by
  intro h
  set x : Fin 8 → ℝ := ![-1/2, 1/2, 1/2, 1/2, 1/2, 1/2, 1/2, 3/2] with hx
  have hmem : x ∈ OMA.S_mo_457634.E8 := by
    refine ⟨Or.inr ?_, 2, ?_⟩
    · intro i
      fin_cases i
      · exact ⟨-1, by norm_num [hx]⟩
      · exact ⟨0, by norm_num [hx]⟩
      · exact ⟨0, by norm_num [hx]⟩
      · exact ⟨0, by norm_num [hx]⟩
      · exact ⟨0, by norm_num [hx]⟩
      · exact ⟨0, by norm_num [hx]⟩
      · exact ⟨0, by norm_num [hx]⟩
      · exact ⟨1, by norm_num [hx]⟩
    · simp [hx, Fin.sum_univ_eight]
      norm_num
  have hsq : ∑ i, x i ^ 2 ≤ 10 := by
    simp [hx, Fin.sum_univ_eight]
    norm_num
  have hset : (Finset.univ.filter (fun i => x i < 0)) = {0} := by
    ext i
    fin_cases i <;> simp [hx] <;> norm_num
  have hodd : ¬ Even (Finset.univ.filter (fun i => x i < 0)).card := by
    rw [hset]
    simp
  exact hodd (h x hmem hsq)
