import OMAStatements.S_mo_366424

-- Reduction mo-366424.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_366424_R1

open OMA.S_mo_366424

def H1 : Prop := (∀ m d, HullOriginal.probability m d =
      ⨆ j : ℕ, (inner {x : Input m d | Good x} j).card *
        (ENNReal.ofReal (1/(2^j:ℝ)))^(m*d))

def H2 : Prop := (∀ m d K : ℕ, 0 < m → 0 < d → 0 < K →
      |(HullOriginal.probability m d).toReal -
        (HullGridLaw.gridPoints K {x : Input m d | Good x}).card/(K:ℝ)^(m*d)| ≤
        HullGridBound.error m (min d m) K)

def H3 : Prop := (∀ m d : ℕ, 0 < m → 0 < d →
      Tendsto (fun K : ℕ => (HullGridLaw.gridPoints K {x : Input m d | Good x}).card/(K:ℝ)^(m*d))
        atTop (𝓝 (HullOriginal.probability m d).toReal))

def H4 : Prop := (∀ m d, m ≤ d → HullOriginal.probability m d = 1) ∧ (∀ m, 2 ≤ m → 2/(m.factorial:ℝ) ≤ (HullOriginal.probability m 2).toReal) ∧ (∀ m, 0 < m → volume.real (HullPlanarRate.iidEvent m) =
      ((((2*(m-1)).choose (m-1) : ℕ):ℝ)/m.factorial)^2 →
      (HullOriginal.probability m 2).toReal ≤ HullPlanarRate.valtrUpper m) ∧ (∀ v : Fin 4 → ℝ × ℝ, (∀ i, 0 < (v i).1) →
      (∀ (σ : Equiv.Perm (Fin 4)) (i j k : Fin 5), i < j → j < k →
        HullFiveGeometry.turn (HullFive.prefixPath v σ i) (HullFive.prefixPath v σ j)
          (HullFive.prefixPath v σ k) ≠ 0) →
      (HullFive.successful v).card = 6 ∨ (HullFive.successful v).card = 8) ∧ ((∀ᶠ m : ℕ in atTop, volume.real (HullPlanarRate.iidEvent m) =
      ((((2*(m-1)).choose (m-1) : ℕ):ℝ)/m.factorial)^2) →
      Tendsto (fun m : ℕ => Real.log (HullOriginal.probability m 2).toReal /
        (((m:ℝ)+1)*Real.log ((m:ℝ)+1))) atTop (𝓝 (-1)))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_366424.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_366424_R1
