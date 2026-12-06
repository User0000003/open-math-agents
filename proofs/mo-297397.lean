import OMAStatements.S_mo_297397
import Mathlib.Tactic

open OMA.S_mo_297397

private lemma mu_sum_divisors (m : ℕ) :
    (∑ d ∈ m.divisors, ArithmeticFunction.moebius d) = if m = 1 then 1 else 0 := by
  rw [← ArithmeticFunction.coe_mul_zeta_apply (f := ArithmeticFunction.moebius) (x := m),
    ArithmeticFunction.moebius_mul_coe_zeta]
  exact ArithmeticFunction.one_apply

theorem OMA.solution : type_of% @OMA.S_mo_297397.main := by
  intro N hN
  classical
  have hM : ∀ n ∈ Finset.Ioc 0 N,
      M (N / n) = ∑ k ∈ Finset.Ioc 0 N, if k ≤ N / n then ArithmeticFunction.moebius k else 0 := by
    intro n hn
    have hn1 : 0 < n := (Finset.mem_Ioc.mp hn).1
    have hle : N / n ≤ N := Nat.div_le_self N n
    show (∑ k ∈ Finset.Ioc 0 (N / n), ArithmeticFunction.moebius k) = _
    rw [← Finset.sum_filter]
    congr 1
    ext k
    simp only [Finset.mem_filter, Finset.mem_Ioc]
    constructor
    · exact fun h => ⟨⟨h.1, le_trans h.2 hle⟩, h.2⟩
    · exact fun h => ⟨h.1.1, h.2⟩
  have hswap :
      (∑ n ∈ Finset.Ioc 0 N, ∑ k ∈ Finset.Ioc 0 N,
          if k ≤ N / n then ArithmeticFunction.moebius k else 0)
        = ∑ k ∈ Finset.Ioc 0 N, ∑ n ∈ Finset.Ioc 0 N,
          if k * n ≤ N then ArithmeticFunction.moebius k else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun n hn => ?_
    have hn1 : 0 < n := (Finset.mem_Ioc.mp hn).1
    have hiff : (k ≤ N / n) ↔ (k * n ≤ N) := Nat.le_div_iff_mul_le hn1
    by_cases h : k * n ≤ N
    · rw [if_pos (hiff.mpr h), if_pos h]
    · rw [if_neg (fun hh => h (hiff.mp hh)), if_neg h]
  have e2 :
      (∑ k ∈ Finset.Ioc 0 N, ∑ n ∈ Finset.Ioc 0 N,
          if k * n ≤ N then ArithmeticFunction.moebius k else 0)
        = ∑ p ∈ (Finset.Ioc 0 N).product (Finset.Ioc 0 N) with (p.1 * p.2 ≤ N),
          ArithmeticFunction.moebius p.1 := by
    rw [← Finset.sum_product', Finset.sum_filter]
    rfl
  have e3 :
      (∑ q ∈ (Finset.Ioc 0 N).product (Finset.Ioc 0 N) with (q.2 ∣ q.1),
          ArithmeticFunction.moebius q.2)
        = ∑ m ∈ Finset.Ioc 0 N, ∑ k ∈ Finset.Ioc 0 N,
          if k ∣ m then ArithmeticFunction.moebius k else 0 := by
    rw [Finset.sum_filter, ← Finset.sum_product']
    rfl
  have hbij :
      (∑ p ∈ (Finset.Ioc 0 N).product (Finset.Ioc 0 N) with (p.1 * p.2 ≤ N),
          ArithmeticFunction.moebius p.1)
        = ∑ q ∈ (Finset.Ioc 0 N).product (Finset.Ioc 0 N) with (q.2 ∣ q.1),
          ArithmeticFunction.moebius q.2 := by
    refine Finset.sum_bij' (fun p _ => (p.1 * p.2, p.1)) (fun q _ => (q.2, q.1 / q.2))
      ?_ ?_ ?_ ?_ ?_
    · rintro ⟨n, k⟩ hp
      obtain ⟨hp1, hp2⟩ := Finset.mem_filter.mp hp
      obtain ⟨hnS, hkS⟩ := Finset.mem_product.mp hp1
      dsimp only at hp2 hnS hkS ⊢
      obtain ⟨hn1, _⟩ := Finset.mem_Ioc.mp hnS
      obtain ⟨hk1, _⟩ := Finset.mem_Ioc.mp hkS
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_Ioc.mpr ⟨Nat.mul_pos hn1 hk1, hp2⟩, hnS⟩,
          dvd_mul_right n k⟩
    · rintro ⟨m, k⟩ hq
      obtain ⟨hq1, hq2⟩ := Finset.mem_filter.mp hq
      obtain ⟨hmS, hkS⟩ := Finset.mem_product.mp hq1
      dsimp only at hq2 hmS hkS ⊢
      obtain ⟨hm1, hmN⟩ := Finset.mem_Ioc.mp hmS
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hkS, ?_⟩, ?_⟩
      · show m / k ∈ Finset.Ioc 0 N
        have hk1 : 0 < k := (Finset.mem_Ioc.mp hkS).1
        exact Finset.mem_Ioc.mpr
          ⟨Nat.div_pos (Nat.le_of_dvd hm1 hq2) hk1, le_trans (Nat.div_le_self m k) hmN⟩
      · show k * (m / k) ≤ N
        rw [Nat.mul_comm, Nat.div_mul_cancel hq2]
        exact hmN
    · rintro ⟨n, k⟩ hp
      obtain ⟨hp1, _⟩ := Finset.mem_filter.mp hp
      obtain ⟨hnS, _⟩ := Finset.mem_product.mp hp1
      have hn1 : 0 < n := (Finset.mem_Ioc.mp hnS).1
      show (n, n * k / n) = (n, k)
      rw [Nat.mul_comm n k, Nat.mul_div_cancel k hn1]
    · rintro ⟨m, k⟩ hq
      obtain ⟨hq1, hq2⟩ := Finset.mem_filter.mp hq
      have hdiv : k ∣ m := hq2
      show (k * (m / k), k) = (m, k)
      rw [Nat.mul_comm k (m / k), Nat.div_mul_cancel hdiv]
    · rintro ⟨n, k⟩ _; rfl
  have hdivsum : ∀ m ∈ Finset.Ioc 0 N,
      (∑ k ∈ Finset.Ioc 0 N, if k ∣ m then ArithmeticFunction.moebius k else 0)
        = ∑ d ∈ m.divisors, ArithmeticFunction.moebius d := by
    intro m hm
    have hm1 : 0 < m := (Finset.mem_Ioc.mp hm).1
    have hmN : m ≤ N := (Finset.mem_Ioc.mp hm).2
    have hm0 : m ≠ 0 := by omega
    rw [← Finset.sum_filter]
    congr 1
    ext k
    rw [Finset.mem_filter, Finset.mem_Ioc, Nat.mem_divisors]
    constructor
    · exact fun h => ⟨h.2, hm0⟩
    · exact fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1 hm1, le_trans (Nat.le_of_dvd hm1 h.1) hmN⟩, h.1⟩
  have hfinal : (∑ m ∈ Finset.Ioc 0 N, if m = 1 then (1 : ℤ) else 0) = 1 := by
    refine Finset.sum_eq_single 1 ?_ ?_
    · intro m _ hm1; rw [if_neg hm1]
    · intro h; exact absurd (Finset.mem_Ioc.mpr ⟨by omega, hN⟩) h
  calc ∑ n ∈ Finset.Ioc 0 N, M (N / n)
      = ∑ n ∈ Finset.Ioc 0 N, ∑ k ∈ Finset.Ioc 0 N,
          if k ≤ N / n then ArithmeticFunction.moebius k else 0 := Finset.sum_congr rfl hM
    _ = ∑ k ∈ Finset.Ioc 0 N, ∑ n ∈ Finset.Ioc 0 N,
          if k * n ≤ N then ArithmeticFunction.moebius k else 0 := hswap
    _ = ∑ p ∈ (Finset.Ioc 0 N).product (Finset.Ioc 0 N) with (p.1 * p.2 ≤ N),
          ArithmeticFunction.moebius p.1 := e2
    _ = ∑ q ∈ (Finset.Ioc 0 N).product (Finset.Ioc 0 N) with (q.2 ∣ q.1),
          ArithmeticFunction.moebius q.2 := hbij
    _ = ∑ m ∈ Finset.Ioc 0 N, ∑ k ∈ Finset.Ioc 0 N,
          if k ∣ m then ArithmeticFunction.moebius k else 0 := e3
    _ = ∑ m ∈ Finset.Ioc 0 N, ∑ d ∈ m.divisors, ArithmeticFunction.moebius d :=
          Finset.sum_congr rfl hdivsum
    _ = ∑ m ∈ Finset.Ioc 0 N, if m = 1 then (1 : ℤ) else 0 :=
          Finset.sum_congr rfl fun m _ => mu_sum_divisors m
    _ = 1 := hfinal
