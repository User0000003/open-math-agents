import OMAStatements.S_mo_324534
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic

/-!
# `mo-324534`: cyclic band matrices have determinant zero when `gcd n w > 1`

The matrix `cyclicBand n w` is `A = ∑_{t < w} S ^ t` where `S` is the cyclic shift.
If a prime `p` divides both `n` and `w`, then `A` kills the vector `j ↦ ζ ^ j` for `ζ` a
primitive `p`-th root of unity: the row `i` of `A v` is `∑_{t < w} ζ ^ (i + t) = ζ ^ i ∑_{t < w} ζ ^ t`,
and `∑_{t < w} ζ ^ t = (w / p) * ∑_{r < p} ζ ^ r = 0`.  Hence `det A = 0` over `ℂ`, hence over `ℤ`.
-/

open OMA.S_mo_324534

namespace Band324

set_option maxHeartbeats 1000000 in
/-- Summing a `p`-periodic function over `p * k` consecutive integers gives `k` full periods. -/
private lemma sum_range_mul_period (p : ℕ) (f : ℕ → ℂ) (hper : ∀ t, f (t + p) = f t) :
    ∀ k : ℕ, ∑ t ∈ Finset.range (p * k), f t = (k : ℂ) * ∑ r ∈ Finset.range p, f r := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
      have hshift : ∀ a t : ℕ, f (p * a + t) = f t := by
        intro a
        induction a with
        | zero => intro t; simp
        | succ a iha =>
            intro t
            have hstep : p * (a + 1) + t = (p * a + t) + p := by ring
            rw [hstep, hper, iha]
      have hstep : p * (k + 1) = p * k + p := by ring
      rw [hstep, Finset.sum_range_add, ih]
      have hsecond : ∑ x ∈ Finset.range p, f (p * k + x) = ∑ r ∈ Finset.range p, f r :=
        Finset.sum_congr rfl fun x _ => hshift k x
      rw [hsecond]
      push_cast
      ring

end Band324

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_324534.main := by
  intro n w hw2 hwn hgcd
  -- a prime dividing both `n` and `w`
  obtain ⟨p, hpp, hpdvd⟩ := Nat.exists_prime_and_dvd (by omega : Nat.gcd n w ≠ 1)
  have hp2 : 2 ≤ p := hpp.two_le
  have hp0 : p ≠ 0 := by omega
  have hpn : p ∣ n := hpdvd.trans (Nat.gcd_dvd_left n w)
  have hpw : p ∣ w := hpdvd.trans (Nat.gcd_dvd_right n w)
  have hn0 : 0 < n := by omega
  obtain ⟨k, hk⟩ := hpw
  -- a primitive `p`-th root of unity
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * ((1 : ℂ) / (p : ℂ))) with hζdef
  have hζ : IsPrimitiveRoot ζ p := by
    rw [hζdef]
    simpa using Complex.isPrimitiveRoot_exp_of_coprime 1 p hp0 (by simp)
  have hζp : ζ ^ p = 1 := hζ.pow_eq_one
  have hζn : ζ ^ n = 1 := (hζ.pow_eq_one_iff_dvd n).mpr hpn
  have hper : ∀ t : ℕ, ζ ^ (t + p) = ζ ^ t := by
    intro t
    rw [pow_add, hζp, mul_one]
  -- the kernel vector
  set v : Fin n → ℂ := fun j => ζ ^ (j : ℕ) with hvdef
  have hne : v ≠ 0 := by
    intro h
    have h0 := congrFun h ⟨0, hn0⟩
    simp [v] at h0
  have key : ∀ i : Fin n,
      ∑ j : Fin n, ((cyclicBand n w).map (Int.castRingHom ℂ)) i j * v j = 0 := by
    intro i
    have hmap : ∀ j : Fin n, ((cyclicBand n w).map (Int.castRingHom ℂ)) i j
        = if ∃ t < w, (i.val + t) % n = j.val then (1 : ℂ) else 0 := by
      intro j
      simp [cyclicBand, Matrix.map_apply]
    simp only [hmap, hvdef]
    -- turn the `if` into a filter
    have step1 : ∑ j : Fin n, (if ∃ t < w, (i.val + t) % n = j.val then (1 : ℂ) else 0) * ζ ^ (j : ℕ)
        = ∑ j : Fin n, (if ∃ t < w, (i.val + t) % n = j.val then ζ ^ (j : ℕ) else 0) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases h : ∃ t < w, (i.val + t) % n = j.val <;> simp [h]
    have h1 : ∑ j : Fin n, (if ∃ t < w, (i.val + t) % n = j.val then ζ ^ (j : ℕ) else 0)
        = ∑ j ∈ Finset.univ.filter (fun j : Fin n => ∃ t < w, (i.val + t) % n = j.val),
            ζ ^ (j : ℕ) := by
      rw [← Finset.sum_filter]
    rw [step1, h1]
    -- the filtered set is the image of `range w`
    have hfilt : Finset.univ.filter (fun j : Fin n => ∃ t < w, (i.val + t) % n = j.val)
        = (Finset.range w).image (fun t => (⟨(i.val + t) % n, Nat.mod_lt _ hn0⟩ : Fin n)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_range]
      constructor
      · rintro ⟨t, ht, ht'⟩
        exact ⟨t, ht, Fin.ext ht'⟩
      · rintro ⟨t, ht, htj⟩
        exact ⟨t, ht, by simpa using congrArg Fin.val htj⟩
    rw [hfilt, Finset.sum_image]
    swap
    · -- injectivity of `t ↦ (i + t) % n` on `range w`
      intro t1 ht1 t2 ht2 heq
      have ht1' : t1 < w := by simpa using ht1
      have ht2' : t2 < w := by simpa using ht2
      have hv1 : (i.val + t1) % n = (i.val + t2) % n := by
        simpa using congrArg Fin.val heq
      have hcase : ∀ t, t < w →
          (i.val + t) % n = if i.val + t < n then i.val + t else i.val + t - n := by
        intro t ht
        by_cases h : i.val + t < n
        · rw [if_pos h, Nat.mod_eq_of_lt h]
        · rw [if_neg h, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hcase t1 ht1', hcase t2 ht2'] at hv1
      by_cases h1 : i.val + t1 < n
      · by_cases h2 : i.val + t2 < n
        · rw [if_pos h1, if_pos h2] at hv1; omega
        · rw [if_pos h1, if_neg h2] at hv1; omega
      · by_cases h2 : i.val + t2 < n
        · rw [if_neg h1, if_pos h2] at hv1; omega
        · rw [if_neg h1, if_neg h2] at hv1; omega
    -- reduce `ζ ^ ((i + t) % n)` to `ζ ^ (i + t)`
    have hmod : ∀ t : ℕ, ζ ^ ((i.val + t) % n) = ζ ^ (i.val + t) := by
      intro t
      have h1 : ζ ^ (i.val + t) = ζ ^ ((i.val + t) % n) := by
        conv_lhs => rw [← Nat.div_add_mod (i.val + t) n]
        rw [pow_add, pow_mul, hζn, one_pow, one_mul]
      exact h1.symm
    simp only [hmod]
    -- factor out `ζ ^ i`
    have hfac : ∑ t ∈ Finset.range w, ζ ^ (i.val + t)
        = ζ ^ i.val * ∑ t ∈ Finset.range w, ζ ^ t := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [pow_add]
    rw [hfac]
    -- the geometric sum over `w = p * k` vanishes
    have hzero : ∑ t ∈ Finset.range w, ζ ^ t = 0 := by
      rw [hk, Band324.sum_range_mul_period p (fun s => ζ ^ s) hper k,
        hζ.geom_sum_eq_zero (by omega : 1 < p), mul_zero]
    rw [hzero, mul_zero]
  -- a nonzero kernel vector forces a zero determinant over `ℂ`
  have hdetC : ((cyclicBand n w).map (Int.castRingHom ℂ)).det = 0 := by
    have hv : Matrix.mulVec ((cyclicBand n w).map (Int.castRingHom ℂ)) v = 0 := by
      funext i
      simpa [Matrix.mulVec, dotProduct] using key i
    exact Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hne, hv⟩
  -- descend to `ℤ`
  have hmap : (Int.castRingHom ℂ) ((cyclicBand n w).det) = 0 := by
    rw [RingHom.map_det, RingHom.mapMatrix_apply]
    exact hdetC
  have h0 : ((cyclicBand n w).det : ℂ) = ((0 : ℤ) : ℂ) := by simpa using hmap
  exact_mod_cast h0
