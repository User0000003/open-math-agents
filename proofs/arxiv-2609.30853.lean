import OMAStatements.S_arxiv_2609_30853

open OMA.S_arxiv_2609_30853

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_30853.main := by
  intro e he he0 hrec n
  have h0 : (0 : ℝ) ≤ e 0 := he 0
  have hpow : (2 : ℝ) ^ (-20 : ℤ) ≤ 1 / 8 := by norm_num
  have he8 : e 0 ≤ 1 / 8 := le_trans he0 hpow
  have hkey : 4 * (e 0) ^ 2 ≤ e 0 / 2 := by
    have h := mul_le_mul_of_nonneg_right he8 h0
    nlinarith [h]
  have hkey0 : (0 : ℝ) ≤ 4 * (e 0) ^ 2 := by nlinarith [h0]
  induction n with
  | zero => simp
  | succ k ih =>
    have htk : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ k := by positivity
    have htk1 : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hsq : (e k) ^ 2 ≤ ((1 / 2 : ℝ) ^ k * e 0) ^ 2 :=
      pow_le_pow_left₀ (he k) ih 2
    have hstep1 : 4 * (e k) ^ 2 ≤ 4 * ((1 / 2 : ℝ) ^ k * e 0) ^ 2 := by nlinarith [hsq]
    have hstep2 : 4 * ((1 / 2 : ℝ) ^ k * e 0) ^ 2 ≤ (1 / 2 : ℝ) ^ (k + 1) * e 0 := by
      have ht2 : ((1 / 2 : ℝ) ^ k) ^ 2 ≤ (1 / 2 : ℝ) ^ k := by
        have hprod : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ k * (1 - (1 / 2 : ℝ) ^ k) :=
          mul_nonneg htk (by linarith)
        nlinarith [hprod]
      have hmul : ((1 / 2 : ℝ) ^ k) ^ 2 * (4 * (e 0) ^ 2) ≤ (1 / 2 : ℝ) ^ k * (e 0 / 2) :=
        mul_le_mul ht2 hkey hkey0 htk
      have hrw : 4 * ((1 / 2 : ℝ) ^ k * e 0) ^ 2 = ((1 / 2 : ℝ) ^ k) ^ 2 * (4 * (e 0) ^ 2) := by
        ring
      have hrw2 : (1 / 2 : ℝ) ^ k * (e 0 / 2) = (1 / 2 : ℝ) ^ (k + 1) * e 0 := by
        rw [pow_succ]; ring
      rw [hrw, ← hrw2]
      exact hmul
    linarith [hrec k, hstep1, hstep2]
