import OMAStatements.S_arxiv_1906_02623

open OMA.S_arxiv_1906_02623

namespace BinomDet

private def M (n : Nat) : Matrix (Fin n) (Fin n) Int := binomMatrix n

private def sh (n : Nat) : Matrix (Fin n) (Fin n) Int :=
  fun k j => if ((k : Nat) + 1 = (j : Nat)) then 1 else 0

private def TT (n : Nat) : Matrix (Fin n) (Fin n) Int := 1 - sh n

private def sd {n : Nat} (j : Fin n) : Fin n := ⟨(j : Nat) - 1, by have := j.isLt; omega⟩

private lemma sd_val {n : Nat} (j : Fin n) : ((sd j : Fin n) : Nat) = (j : Nat) - 1 := rfl

private lemma TT_apply (n : Nat) (k j : Fin n) :
    TT n k j = (if k = j then 1 else 0) - (if ((k : Nat) + 1 = (j : Nat)) then 1 else 0) := by
  simp [TT, sh, Matrix.one_apply]

private lemma TT_zero_col (k : Nat) (i : Fin (k + 1)) :
    TT (k + 1) i 0 = if i = 0 then 1 else 0 := by
  rw [TT_apply]
  have h : ((0 : Fin (k + 1)) : Nat) = 0 := rfl
  rw [h]
  simp

private lemma TT_submatrix (k : Nat) :
    (TT (k + 1)).submatrix (Fin.succ) (Fin.succ) = TT k := by
  ext i j
  rw [Matrix.submatrix_apply, TT_apply, TT_apply]
  have h1 : ((i.succ : Fin (k + 1)) = j.succ) <-> (i = j) := Fin.succ_inj
  have h2 : (((i.succ : Fin (k + 1)) : Nat) + 1 = ((j.succ : Fin (k + 1)) : Nat)) <->
      ((i : Nat) + 1 = (j : Nat)) := by
    rw [Fin.val_succ, Fin.val_succ]
    constructor <;> intro h' <;> omega
  rw [if_congr h1 rfl rfl, if_congr h2 rfl rfl]

private lemma det_TT : forall n : Nat, (TT n).det = 1
  | 0 => by simp [TT]
  | (k + 1) => by
    rw [Matrix.det_succ_column_zero]
    rw [Finset.sum_eq_single (0 : Fin (k + 1))]
    · rw [Fin.succAbove_zero, TT_submatrix k, det_TT k]
      simp [TT_zero_col k 0]
    · intro i _ hi
      rw [TT_zero_col k i]
      simp [hi]
    · intro h
      exact absurd (Finset.mem_univ _) h

private lemma mul_ite_one (a : Int) (c : Prop) [Decidable c] :
    a * (if c then (1 : Int) else 0) = if c then a else 0 := by
  split_ifs <;> simp

private lemma sum_delta {n : Nat} (A : Matrix (Fin n) (Fin n) Int) (i j : Fin n) :
    (∑ k : Fin n, (if k = j then A i k else 0)) = A i j := by
  rw [Finset.sum_eq_single j]
  · simp
  · intro k _ hk
    simp [hk]
  · intro h
    exact absurd (Finset.mem_univ j) h

private lemma sum_shift {n : Nat} (f : Fin n → Int) (j : Fin n) :
    (∑ k : Fin n, (if ((k : Nat) + 1 = (j : Nat)) then f k else 0)) =
      if ((j : Nat) = 0) then 0 else f (sd j) := by
  by_cases hj : ((j : Nat) = 0)
  · rw [if_pos hj]
    refine Finset.sum_eq_zero (fun k _ => ?_)
    simp [hj]
  · rw [if_neg hj]
    rw [Finset.sum_eq_single (sd j)]
    · have hc : ((sd j : Nat) + 1 = (j : Nat)) := by rw [sd_val]; omega
      rw [if_pos hc]
    · intro k _ hk
      by_cases h : ((k : Nat) + 1 = (j : Nat))
      · exfalso
        apply hk
        apply Fin.ext
        rw [sd_val]
        omega
      · exact if_neg h
    · intro h
      exact absurd (Finset.mem_univ (sd j)) h

private lemma mul_TT_apply (n : Nat) (A : Matrix (Fin n) (Fin n) Int) (i j : Fin n) :
    (A * TT n) i j = A i j - (if ((j : Nat) = 0) then 0 else A i (sd j)) := by
  have hterm : forall k : Fin n, A i k * TT n k j =
      (if k = j then A i k else 0) - (if ((k : Nat) + 1 = (j : Nat)) then A i k else 0) := by
    intro k
    rw [TT_apply, mul_sub, mul_ite_one, mul_ite_one]
  rw [Matrix.mul_apply]
  calc (∑ k : Fin n, A i k * TT n k j)
      = ∑ k : Fin n, ((if k = j then A i k else 0) -
          (if ((k : Nat) + 1 = (j : Nat)) then A i k else 0)) :=
        Finset.sum_congr rfl (fun k _ => hterm k)
    _ = (∑ k : Fin n, (if k = j then A i k else 0)) -
          (∑ k : Fin n, (if ((k : Nat) + 1 = (j : Nat)) then A i k else 0)) :=
        Finset.sum_sub_distrib (fun k => if k = j then A i k else 0)
          (fun k => if ((k : Nat) + 1 = (j : Nat)) then A i k else 0)
    _ = A i j - (if ((j : Nat) = 0) then 0 else A i (sd j)) := by
        rw [sum_delta, sum_shift]

private lemma choose_pascal (a b : Nat) (hb : 0 < b) :
    (((a + 1).choose b : Nat) : Int) = ((a.choose (b - 1) : Nat) : Int) + ((a.choose b : Nat) : Int) := by
  have h : (a + 1).choose b = a.choose (b - 1) + a.choose b := by
    have key := Nat.choose_succ_succ a (b - 1)
    have hb' : Nat.succ (b - 1) = b := by omega
    rw [hb'] at key
    exact key
  rw [h, Nat.cast_add]

private lemma M_mul_TT_val (n : Nat) (i j : Fin n) :
    (M n * TT n) i j =
      if ((j : Nat) = 0) then 1 else ((((i : Nat) + (j : Nat)).choose (i : Nat)) : Int) := by
  rw [mul_TT_apply]
  by_cases hj : ((j : Nat) = 0)
  · rw [if_pos hj, if_pos hj]
    have h1 : ((i : Nat) + 1 + (j : Nat)) = ((i : Nat) + 1) := by omega
    simp [M, binomMatrix, h1]
  · rw [if_neg hj, if_neg hj]
    have e1 : ((i : Nat) + 1 + (j : Nat)) = ((i : Nat) + (j : Nat)) + 1 := by omega
    have e2 : ((i : Nat) + 1 + ((sd j : Fin n) : Nat)) = ((i : Nat) + (j : Nat)) := by
      rw [sd_val]; omega
    have hMi : M n i j = ((((i : Nat) + 1 + (j : Nat)).choose ((i : Nat) + 1) : Nat) : Int) := rfl
    have hMs : M n i (sd j) = ((((i : Nat) + 1 + ((sd j : Fin n) : Nat)).choose ((i : Nat) + 1) : Nat) : Int) := rfl
    rw [hMi, hMs, e1, e2, Nat.choose_succ_succ]
    push_cast
    ring

private lemma choose_pascal_nat (a b : Nat) (hb : 0 < b) :
    (a + 1).choose b = a.choose (b - 1) + a.choose b := by
  have key := Nat.choose_succ_succ a (b - 1)
  have hb' : Nat.succ (b - 1) = b := by omega
  rw [hb'] at key
  exact key

private lemma M_TT_TT_val (n : Nat) (i j : Fin n) :
    (M n * TT n * TT n) i j =
      if ((j : Nat) = 0) then 1 else if ((i : Nat) = 0) then 0 else
        ((((i : Nat) + (j : Nat)) - 1).choose ((i : Nat) - 1) : Int) := by
  rw [mul_TT_apply, M_mul_TT_val, M_mul_TT_val, sd_val]
  by_cases hj : ((j : Nat) = 0)
  · simp only [if_pos hj]
    norm_num
  · simp only [if_neg hj]
    by_cases hc : ((j : Nat) - 1 = 0)
    · simp only [if_pos hc]
      have hj1 : (j : Nat) = 1 := by omega
      by_cases hi : ((i : Nat) = 0)
      · simp only [if_pos hi]
        have h1 : ((((i : Nat) + (j : Nat)).choose (i : Nat) : Nat) : Int) = 1 := by
          rw [hi, hj1, Nat.choose_zero_right]
          norm_num
        rw [h1]
        norm_num
      · simp only [if_neg hi]
        have hgt : 0 < (i : Nat) := by omega
        have h1 : ((((i : Nat) + (j : Nat)).choose (i : Nat) : Nat) : Int) = ((i : Nat) : Int) + 1 := by
          rw [hj1, Nat.choose_succ_self_right]
          push_cast
          ring
        have h2 : (((((i : Nat) + (j : Nat)) - 1).choose ((i : Nat) - 1) : Nat) : Int) = ((i : Nat) : Int) := by
          rw [hj1]
          have e : ((i : Nat) + 1) - 1 = (i : Nat) := by omega
          rw [e]
          have hcs := Nat.choose_succ_self_right ((i : Nat) - 1)
          have e2 : ((i : Nat) - 1) + 1 = (i : Nat) := by omega
          rw [e2] at hcs
          rw [hcs]
        rw [h1, h2]
        ring
    · simp only [if_neg hc]
      by_cases hi : ((i : Nat) = 0)
      · simp only [if_pos hi]
        have hA : ((((i : Nat) + (j : Nat)).choose (i : Nat) : Nat) : Int) = 1 := by
          rw [hi, Nat.choose_zero_right]
          norm_num
        have hB : ((((i : Nat) + ((j : Nat) - 1)).choose (i : Nat) : Nat) : Int) = 1 := by
          rw [hi, Nat.choose_zero_right]
          norm_num
        rw [hA, hB]
        norm_num
      · simp only [if_neg hi]
        have hgt : 0 < (i : Nat) := by omega
        have e2 : ((i : Nat) + ((j : Nat) - 1)) = ((i : Nat) + (j : Nat) - 1) := by omega
        have hp := choose_pascal_nat ((i : Nat) + (j : Nat) - 1) (i : Nat) hgt
        have e1 : ((i : Nat) + (j : Nat) - 1) + 1 = ((i : Nat) + (j : Nat)) := by omega
        rw [e1] at hp
        rw [e2, hp]
        push_cast
        ring

private lemma minor_eq (k : Nat) :
    ((M (k + 1) * TT (k + 1) * TT (k + 1)).submatrix Fin.succ Fin.succ) = (M k).transpose := by
  ext i j
  rw [Matrix.submatrix_apply, M_TT_TT_val, Matrix.transpose_apply]
  have h1 : ((j.succ : Fin (k + 1)) : Nat) = (j : Nat) + 1 := rfl
  have h2 : ((i.succ : Fin (k + 1)) : Nat) = (i : Nat) + 1 := rfl
  rw [h1, h2]
  have hjne : ¬ (((j : Nat) + 1) = 0) := by omega
  have hine : ¬ (((i : Nat) + 1) = 0) := by omega
  rw [if_neg hjne, if_neg hine]
  have hM : M k j i = ((((j : Nat) + 1 + (i : Nat)).choose ((j : Nat) + 1) : Nat) : Int) := rfl
  rw [hM]
  have e1 : ((i : Nat) + 1) + ((j : Nat) + 1) - 1 = (i : Nat) + (j : Nat) + 1 := by omega
  have e2 : ((i : Nat) + 1) - 1 = (i : Nat) := by omega
  have e3 : ((j : Nat) + 1 + (i : Nat)) = (i : Nat) + (j : Nat) + 1 := by omega
  rw [e1, e2, e3]
  have hs := Nat.choose_symm (n := (i : Nat) + (j : Nat) + 1) (k := (i : Nat)) (by omega)
  have e4 : ((i : Nat) + (j : Nat) + 1) - (i : Nat) = (j : Nat) + 1 := by omega
  rw [e4] at hs
  rw [hs]

private lemma det_M : forall n : Nat, (M n).det = 1
  | 0 => by simp [M]
  | (k + 1) => by
    have hdet : (M (k + 1) * TT (k + 1) * TT (k + 1)).det = (M (k + 1)).det := by
      rw [Matrix.det_mul, Matrix.det_mul, det_TT]
      ring
    have hNdet : (M (k + 1) * TT (k + 1) * TT (k + 1)).det = (M k).det := by
      rw [Matrix.det_succ_row_zero]
      rw [Finset.sum_eq_single (0 : Fin (k + 1))]
      · rw [Fin.succAbove_zero, minor_eq k, Matrix.det_transpose, det_M k]
        have h0 : (M (k + 1) * TT (k + 1) * TT (k + 1)) 0 0 = 1 := by
          rw [M_TT_TT_val]
          simp
        rw [h0]
        norm_num
      · intro j _ hj
        have hjne : ¬ ((j : Nat) = 0) := by
          intro h
          exact hj (Fin.ext (by simpa using h))
        have hz : (M (k + 1) * TT (k + 1) * TT (k + 1)) 0 j = 0 := by
          rw [M_TT_TT_val, if_neg hjne]
          simp
        rw [hz]
        ring
      · intro h
        exact absurd (Finset.mem_univ _) h
    calc (M (k + 1)).det = (M (k + 1) * TT (k + 1) * TT (k + 1)).det := hdet.symm
      _ = (M k).det := hNdet
      _ = 1 := det_M k

end BinomDet

theorem OMA.solution : type_of% @OMA.S_arxiv_1906_02623.main := by
  intro n hn
  exact BinomDet.det_M n
