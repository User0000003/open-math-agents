import OMAStatements.S_mo_132653

-- Reduction mo-132653.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_132653_R1

open OMA.S_mo_132653

def H1 : Prop := (∀ {n : ℕ} (w : Fin n → ℕ) {a b : Fin n}, a ≠ b → ∀ k,
      ∑ t ∈ Finset.Ioc 0 (load w Finset.univ), count w a b k t =
        (n-2).choose k * (w b - w a))

def H2 : Prop := (∀ {n : ℕ} (w : Fin n → ℕ) (a b : Fin n) (k t : ℕ),
      (∀ i, w a ≤ w i) → (∀ i, w i ≤ w b) →
      (t ≤ (k+1)*w a ∨ (k+1)*w b < t) → count w a b k t = 0)

def H3 : Prop := (∀ {n : ℕ} (w : Fin n → ℕ) {a b : Fin n}, a ≠ b → ∀ {k t},
      k ≤ n-2 → t ≤ load w Finset.univ+1 →
      count w a b k t = count w a b (n-2-k) (load w Finset.univ+1-t))

def H4 : Prop := (∀ {m n k : ℕ}, 0<n → k≤n → ∀ (low high : ℕ) {h η : ℝ},
      0<h → 0<η → failureProbability (m:=m) (n:=n) k low high h η ≤
        (BinExtremes.one n (BinExtremes.below high) m 0)^n +
        (BinExtremes.one n (BinExtremes.above low) m 0)^n + ((k:ℝ)*((m:ℝ)/n)/h^2)/η) ∧ (∀ {m n k : ℕ}, 2≤n → 2*(k+1)≤n → 256≤Real.log (n:ℝ) → Real.log (n:ℝ)≤(m:ℝ)/n →
      ∀ {ε : ℝ}, 0<ε → centralFailure m n k ε ≤ PivotalLimits.error n ((m:ℝ)/n) k (ε/4)) ∧ (∀ (m k : ℕ → ℕ), (∀ᶠ n : ℕ in atTop, Real.log (n:ℝ) ≤ (m n:ℝ)/n) →
      Tendsto (fun n => (k n:ℝ)/Real.log (n:ℝ)) atTop (𝓝 0) → ∀ ε : ℝ, 0<ε →
      Tendsto (fun n => centralFailure (m n) n (k n) ε) atTop (𝓝 0))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_132653.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_132653_R1
