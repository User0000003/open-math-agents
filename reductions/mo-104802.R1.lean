import OMAStatements.S_mo_104802

-- Reduction mo-104802.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_104802_R1

open OMA.S_mo_104802

def H1 : Prop := (∀ (a b : ℝ), a ≤ b → ∀ (g v : ℝ → ℝ),
      ContDiff ℝ 2 g → ContDiff ℝ 2 v →
      v a = 0 → v b = 0 → deriv v a = 0 → deriv v b = 0 →
      (∫ x in a..b, g x * (v x - deriv (deriv v) x)) =
        ∫ x in a..b, (g x - deriv (deriv g) x) * v x)

def H2 : Prop := (∀ (a b : ℝ), a ≤ b → ∀ (F : (ℝ → ℝ) → ℝ) (u g v : ℝ → ℝ),
      ContDiff ℝ 2 u → ContDiff ℝ 2 g → ContDiff ℝ 2 v →
      v a = 0 → v b = 0 → deriv v a = 0 → deriv v b = 0 →
      (∀ w : ℝ → ℝ, Continuous w →
        HasDerivAt (fun t : ℝ => F (fun x => (u x - deriv (deriv u) x) + t * w x))
          (∫ x in a..b, g x * w x) 0) →
      HasDerivAt (fun t : ℝ => F (fun x => (u x + t * v x) -
        deriv (deriv (fun y => u y + t * v y)) x))
        (∫ x in a..b, (g x - deriv (deriv g) x) * v x) 0)

def H3 : Prop := (∀ (g v : ℝ → ℝ),
      ContDiff ℝ 2 g → ContDiff ℝ 2 v → HasCompactSupport v →
      (∫ x : ℝ, g x * (v x - deriv (deriv v) x)) =
        ∫ x : ℝ, (g x - deriv (deriv g) x) * v x)

def H4 : Prop := (∀ (F : (ℝ → ℝ) → ℝ) (u g v : ℝ → ℝ),
      ContDiff ℝ 2 u → ContDiff ℝ 2 g → ContDiff ℝ 2 v → HasCompactSupport v →
      (∀ w : ℝ → ℝ, Continuous w → HasCompactSupport w →
        HasDerivAt (fun t : ℝ => F (fun x => (u x - deriv (deriv u) x) + t * w x))
          (∫ x : ℝ, g x * w x) 0) →
      HasDerivAt (fun t : ℝ => F (fun x => (u x + t * v x) -
        deriv (deriv (fun y => u y + t * v y)) x))
        (∫ x : ℝ, (g x - deriv (deriv g) x) * v x) 0)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_104802.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_104802_R1
