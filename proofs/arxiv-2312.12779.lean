import OMAStatements.S_arxiv_2312_12779

namespace OMA.S_arxiv_2312_12779

noncomputable def proj (p : (ℤ × ℤ) × (ℤ × ℤ)) : (ℤ × ℤ) × ℤ := (p.1, p.2.1)

def mOf (N : ℕ) : ℕ := (N + 1) / 2

noncomputable def lowerSet (N : ℕ) : Finset ((ℤ × ℤ) × ℤ) :=
  ((Finset.Ico (0 : ℤ) ((mOf N : ℕ) : ℤ)) ×ˢ
      Finset.Ico (0 : ℤ) (((N ^ 2 - (mOf N - 1) ^ 2 : ℕ)) : ℤ)) ×ˢ
    (Finset.Ico (0 : ℤ) ((mOf N : ℕ) : ℤ))

lemma proj_inj (N : ℕ) : ∀ p ∈ incidences N, ∀ q ∈ incidences N, proj p = proj q → p = q := by
  intro p hp q hq h
  simp only [incidences, Finset.mem_filter, Finset.mem_product] at hp hq
  simp only [proj, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  have e1 : p.2.2 = p.1.2 + (p.2.1 - p.1.1) ^ 2 := by linarith [hp.2]
  have e2 : q.2.2 = q.1.2 + (q.2.1 - q.1.1) ^ 2 := by linarith [hq.2]
  have h3 : p.2.2 = q.2.2 := by rw [e1, e2, h1, h2]
  exact Prod.ext h1 (Prod.ext h2 h3)

lemma card_Ico_nat (N : ℕ) : (Finset.Ico (0 : ℤ) ((N : ℕ) : ℤ)).card = N := by
  rw [Int.card_Ico, sub_zero, Int.toNat_natCast]

lemma upper (N : ℕ) : (incidences N).card ≤ N ^ 4 := by
  have hinj := Finset.card_image_of_injOn (proj_inj N)
  have hsub : (incidences N).image proj ⊆ (grid N).product (Finset.Ico 0 (N : ℤ)) := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    have hp' := (Finset.mem_filter.mp hp).1
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp'
    obtain ⟨hg1, hg2⟩ := Finset.mem_product.mp hp2
    exact Finset.mem_product.mpr ⟨hp1, hg1⟩
  have hle : ((incidences N).image proj).card ≤ ((grid N).product (Finset.Ico 0 (N : ℤ))).card :=
    Finset.card_le_card hsub
  rw [hinj] at hle
  have hgrid : (grid N).card = N * N ^ 2 := by
    rw [grid, Finset.card_product, card_Ico_nat, card_Ico_nat]
  have hprod : ((grid N).product (Finset.Ico 0 (N : ℤ))).card = N ^ 4 := by
    rw [show ((grid N).product (Finset.Ico 0 (N : ℤ))).card
        = (grid N).card * (Finset.Ico 0 (N : ℤ)).card from Finset.card_product _ _]
    rw [hgrid, card_Ico_nat]
    ring
  rw [hprod] at hle
  exact hle

lemma lower_sub (N : ℕ) : lowerSet N ⊆ (incidences N).image proj := by
  intro x hx
  obtain ⟨hx1, hx2⟩ := Finset.mem_product.mp hx
  obtain ⟨hxA, hxB⟩ := Finset.mem_product.mp hx1
  rw [Finset.mem_Ico] at hxA hxB hx2
  obtain ⟨hxA1, hxA2⟩ := hxA
  obtain ⟨hxB1, hxB2⟩ := hxB
  obtain ⟨hx21, hx22⟩ := hx2
  have hN2 : ((N ^ 2 : ℕ) : ℤ) = (N : ℤ) ^ 2 := by push_cast; ring
  have hm1 : 1 ≤ mOf N := by
    have h : (0 : ℤ) < (mOf N : ℤ) := by linarith
    omega
  have hmle : mOf N ≤ N := by
    simp only [mOf]
    omega
  have hsq : (mOf N - 1) ^ 2 ≤ N ^ 2 := by
    have h : mOf N - 1 ≤ N := by omega
    exact Nat.pow_le_pow_left h 2
  have hcastB : (((N ^ 2 - (mOf N - 1) ^ 2 : ℕ)) : ℤ) = (N : ℤ) ^ 2 - (((mOf N - 1 : ℕ)) : ℤ) ^ 2 := by
    rw [Nat.cast_sub hsq]
    push_cast
    ring
  have hcastm1 : (((mOf N - 1 : ℕ)) : ℤ) = (mOf N : ℤ) - 1 := by
    rw [Nat.cast_sub hm1]
    norm_num
  have hmc : (mOf N : ℤ) ≤ (N : ℤ) := by exact_mod_cast hmle
  have hy1N : x.1.2 < (N : ℤ) ^ 2 := by
    have h : (((N ^ 2 - (mOf N - 1) ^ 2 : ℕ)) : ℤ) ≤ ((N ^ 2 : ℕ) : ℤ) := by
      exact_mod_cast Nat.sub_le (N ^ 2) ((mOf N - 1) ^ 2)
    rw [← hN2]
    linarith
  have hbound : (x.2 - x.1.1) ^ 2 ≤ (((mOf N - 1 : ℕ)) : ℤ) ^ 2 := by
    have hup : x.2 - x.1.1 ≤ (((mOf N - 1 : ℕ)) : ℤ) := by
      rw [hcastm1]; linarith
    have hdown : -((((mOf N - 1 : ℕ)) : ℤ)) ≤ x.2 - x.1.1 := by
      rw [hcastm1]; linarith
    nlinarith [hup, hdown, sq_nonneg ((x.2 - x.1.1) - (((mOf N - 1 : ℕ)) : ℤ)),
      sq_nonneg ((x.2 - x.1.1) + (((mOf N - 1 : ℕ)) : ℤ))]
  have hy2 : x.1.2 + (x.2 - x.1.1) ^ 2 < (N : ℤ) ^ 2 := by
    have h : x.1.2 + (x.2 - x.1.1) ^ 2 < (((N ^ 2 - (mOf N - 1) ^ 2 : ℕ)) : ℤ)
        + (((mOf N - 1 : ℕ)) : ℤ) ^ 2 := by linarith
    rw [hcastB] at h
    linarith
  refine Finset.mem_image.mpr ⟨((x.1.1, x.1.2), (x.2, x.1.2 + (x.2 - x.1.1) ^ 2)), ?_, ?_⟩
  · rw [incidences, Finset.mem_filter, Finset.mem_product]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [grid, Finset.mem_product, Finset.mem_Ico, Finset.mem_Ico]
      exact ⟨⟨hxA1, by linarith⟩, ⟨hxB1, hy1N⟩⟩
    · rw [grid, Finset.mem_product, Finset.mem_Ico, Finset.mem_Ico]
      exact ⟨⟨hx21, by linarith⟩, ⟨by linarith [sq_nonneg (x.2 - x.1.1)], hy2⟩⟩
    · ring
  · simp only [proj]

lemma lower_card (N : ℕ) :
    (lowerSet N).card = mOf N * (N ^ 2 - (mOf N - 1) ^ 2) * mOf N := by
  simp only [lowerSet, Finset.card_product, card_Ico_nat]

lemma arith (N : ℕ) (hN : 1 ≤ N) :
    N ^ 4 ≤ 8 * (mOf N * (N ^ 2 - (mOf N - 1) ^ 2) * mOf N) := by
  set m := mOf N with hm
  have hNm : N ≤ 2 * m := by rw [hm]; simp only [mOf]; omega
  have h2m : 2 * m ≤ N + 2 := by rw [hm]; simp only [mOf]; omega
  have hm1 : 1 ≤ m := by omega
  have hsq : (m - 1) ^ 2 ≤ N ^ 2 := by
    have h : m - 1 ≤ N := by omega
    exact Nat.pow_le_pow_left h 2
  have key : (N : ℤ) ^ 4 ≤ 8 * ((m : ℤ) * ((N : ℤ) ^ 2 - (((m - 1 : ℕ)) : ℤ) ^ 2) * (m : ℤ)) := by
    have hmc : (((m - 1 : ℕ)) : ℤ) = (m : ℤ) - 1 := by
      rw [Nat.cast_sub hm1]; norm_num
    rw [hmc]
    have h1 : (N : ℤ) ^ 2 ≤ 4 * (m : ℤ) ^ 2 := by
      have h : (N : ℤ) ≤ 2 * (m : ℤ) := by exact_mod_cast hNm
      nlinarith
    have h2 : 4 * ((m : ℤ) - 1) ^ 2 ≤ (N : ℤ) ^ 2 := by
      have h : (2 : ℤ) * (m : ℤ) ≤ (N : ℤ) + 2 := by
        have h' : (2 * m : ℕ) ≤ N + 2 := h2m
        exact_mod_cast h'
      nlinarith
    have h3 : 3 * (N : ℤ) ^ 2 ≤ 4 * ((N : ℤ) ^ 2 - ((m : ℤ) - 1) ^ 2) := by nlinarith
    have h4 : 3 * (N : ℤ) ^ 4 ≤ 16 * ((m : ℤ) ^ 2 * ((N : ℤ) ^ 2 - ((m : ℤ) - 1) ^ 2)) := by
      have hmm : (N : ℤ) ^ 2 * (3 * (N : ℤ) ^ 2)
          ≤ (4 * (m : ℤ) ^ 2) * (4 * ((N : ℤ) ^ 2 - ((m : ℤ) - 1) ^ 2)) :=
        mul_le_mul h1 h3 (by positivity) (by positivity)
      nlinarith [hmm]
    nlinarith [h4]
  have hcast : ((m * (N ^ 2 - (m - 1) ^ 2) * m : ℕ) : ℤ)
      = (m : ℤ) * ((N : ℤ) ^ 2 - (((m - 1 : ℕ)) : ℤ) ^ 2) * (m : ℤ) := by
    have hc1 : ((N ^ 2 - (m - 1) ^ 2 : ℕ) : ℤ) = (N : ℤ) ^ 2 - (((m - 1 : ℕ)) : ℤ) ^ 2 := by
      rw [Nat.cast_sub hsq]
      push_cast
      ring
    push_cast
    rw [hc1]
  rw [← hcast] at key
  exact_mod_cast key

lemma lower (N : ℕ) (hN : 1 ≤ N) : N ^ 4 ≤ 8 * (incidences N).card := by
  have h1 : (lowerSet N).card ≤ (incidences N).card := by
    rw [← Finset.card_image_of_injOn (proj_inj N)]
    exact Finset.card_le_card (lower_sub N)
  rw [lower_card N] at h1
  have h2 := arith N hN
  linarith

end OMA.S_arxiv_2312_12779

open OMA.S_arxiv_2312_12779

theorem OMA.solution : type_of% @OMA.S_arxiv_2312_12779.main := by
  intro N
  refine ⟨?_, upper N⟩
  rcases Nat.eq_zero_or_pos N with h | h
  · subst h
    simp
  · exact lower N h
