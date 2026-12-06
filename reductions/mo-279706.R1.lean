import OMAStatements.S_mo_279706

-- Reduction mo-279706.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_279706_R1

open OMA.S_mo_279706

def H1 : Prop := ∀ {r b : ℕ} (hr : 0 < r) (hb : 0 < b)
    (f : (Fin b → Circle) → Fin r → Fin b)
    (valid : ∀ ω, IsOptimal (equallySpaced r) ω (f ω) ∨
      IsSerialGreedy (equallySpaced r) ω (f ω))
    (i : Fin r) (meas : Measurable fun ω : Fin b → Circle =>
      dist (ω (f ω i)) (equallySpaced r i)), 0 ≤ (∫ ω, dist (ω (f ω i)) (equallySpaced r i) ∂samples b) - 1/(2*((b:ℝ)+1))

def H2 : Prop := ∀ {r b : ℕ} (hr : 0 < r) (hb : 0 < b)
    (f : (Fin b → Circle) → Fin r → Fin b)
    (valid : ∀ ω, IsOptimal (equallySpaced r) ω (f ω) ∨
      IsSerialGreedy (equallySpaced r) ω (f ω))
    (i : Fin r) (meas : Measurable fun ω : Fin b → Circle =>
      dist (ω (f ω i)) (equallySpaced r i)), (∫ ω, dist (ω (f ω i)) (equallySpaced r i) ∂samples b) - 1/(2*((b:ℝ)+1)) ≤
      (r:ℝ)/2*(1-1/(r:ℝ))^b

def H3 : Prop := ∀ {r b : ℕ} (hr : 0 < r) (hb : 0 < b)
    (f : (Fin b → Circle) → Fin r → Fin b)
    (valid : ∀ ω, IsOptimal (equallySpaced r) ω (f ω) ∨
      IsSerialGreedy (equallySpaced r) ω (f ω))
    (i : Fin r) (meas : Measurable fun ω : Fin b → Circle =>
      dist (ω (f ω i)) (equallySpaced r i)), 0 ≤ (∫ ω, (dist (ω (f ω i)) (equallySpaced r i))^2 ∂samples b) -
        1/(2*((b:ℝ)+1)*((b:ℝ)+2))

def H4 : Prop := ∀ {r b : ℕ} (hr : 0 < r) (hb : 0 < b)
    (f : (Fin b → Circle) → Fin r → Fin b)
    (valid : ∀ ω, IsOptimal (equallySpaced r) ω (f ω) ∨
      IsSerialGreedy (equallySpaced r) ω (f ω))
    (i : Fin r) (meas : Measurable fun ω : Fin b → Circle =>
      dist (ω (f ω i)) (equallySpaced r i)), (∫ ω, (dist (ω (f ω i)) (equallySpaced r i))^2 ∂samples b) -
        1/(2*((b:ℝ)+1)*((b:ℝ)+2)) ≤ (r:ℝ)/4*(1-1/(r:ℝ))^b

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_279706.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_279706_R1
