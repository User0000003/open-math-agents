import OMAStatements.S_mo_180190

-- Reduction mo-180190.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_180190_R1

open OMA.S_mo_180190

def H1 : Prop := ∀ {m n : ℕ} [NeZero n] (hm : 0 < m) (hmn : m ≤ n)
    (a : Fin m → ℝ) (b : Fin n → ℝ) (ha : ∑ i, (a i)^2 = 1) (hb : ∑ j, (b j)^2 = 1), Module.finrank ℝ (ImageSpace a b) = m+n-1

def H2 : Prop := ∀ {m n : ℕ} [NeZero n] (hm : 0 < m) (hmn : m ≤ n)
    (a : Fin m → ℝ) (b : Fin n → ℝ) (ha : ∑ i, (a i)^2 = 1) (hb : ∑ j, (b j)^2 = 1), (∀ x y, frobSq (transform a b (x,y)) = ∑ i, ∑ j, (a i*x j+y i*b j)^2)

def H3 : Prop := ∀ {m n : ℕ} [NeZero n] (hm : 0 < m) (hmn : m ≤ n)
    (a : Fin m → ℝ) (b : Fin n → ℝ) (ha : ∑ i, (a i)^2 = 1) (hb : ∑ j, (b j)^2 = 1), (∀ ε : ℝ, 0 < ε →
      (∀ C, Covers ε (body a b) C → (1/(Real.sqrt m*ε))^(m+n-1) ≤ (C.card:ℝ)) ∧
      ∃ C, Covers ε (body a b) C ∧ (C.card:ℝ) ≤ (1+2/ε)^(m+n-1))

def H4 : Prop := ∀ {m n : ℕ} [NeZero n] (hm : 0 < m) (hmn : m ≤ n)
    (a : Fin m → ℝ) (b : Fin n → ℝ) (ha : ∑ i, (a i)^2 = 1) (hb : ∑ j, (b j)^2 = 1), (∀ i j, a=Pi.single i 1 → b=Pi.single j 1 → ∀ ε : ℝ, 0 < ε →
      ∀ C, Covers ε (body a b) C → (1/(Real.sqrt 2*ε))^(m+n-1) ≤ (C.card:ℝ))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_180190.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_180190_R1
