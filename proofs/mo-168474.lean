import OMAStatements.S_mo_168474
import Mathlib.Tactic

private lemma sum_indicator {n : ℕ} (a : ℕ) (ha : a < n) :
    (∑ j : Fin n, (if (j : ℕ) = a then (1:ℤ) else 0)) = 1 := by
  rw [Fin.sum_univ_eq_sum_range (fun k => (if k = a then (1:ℤ) else 0))]
  rw [Finset.sum_ite_eq']
  simp [ha]

theorem OMA.solution : type_of% @OMA.S_mo_168474.main := by
  intro n hn
  have hn0 : 0 < n := by omega
  have hn1 : 1 < n := by omega
  have hne : (⟨0, hn0⟩ : Fin n) ≠ ⟨1, hn1⟩ := by
    intro h
    simpa using congrArg Fin.val h
  refine ⟨fun j : Fin n => (if (j : ℕ) = 0 then (1:ℤ) else 0) - (if (j : ℕ) = 1 then (1:ℤ) else 0),
    ?_, ?_, ?_⟩
  · intro h
    have h0 := congrFun h ⟨0, hn0⟩
    simp at h0
  · intro i
    by_cases hcase0 : (i : ℕ) = 0
    · right; right
      simp [hcase0]
    · by_cases hcase1 : (i : ℕ) = 1
      · left
        simp [hcase1]
      · right; left
        simp [hcase0, hcase1]
  · intro _
    simp only [one_mul]
    rw [Finset.sum_sub_distrib, sum_indicator 0 hn0, sum_indicator 1 hn1]
    norm_num
