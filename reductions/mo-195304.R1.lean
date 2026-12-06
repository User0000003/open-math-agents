import OMAStatements.S_mo_195304

-- Reduction mo-195304.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_195304_R1

open OMA.S_mo_195304

def H1 : Prop := ∀ (b l k f : ℝ → ℝ) (q : ℝ) (u : ℝ → ℝ → ℝ), ContDiff ℝ 1 b → ContDiff ℝ 1 l → ContDiff ℝ ∞ k → ContDiff ℝ ∞ f → deriv f 0 = q*f 0 → f 1 = (∫ y in (0:ℝ)..1, k y*f y) → (∀ x ∈ Set.Icc (0:ℝ) 1, ∀ t ≥ 0, u x t = F b l k f q u x t) → (∀ x ∈ Set.Ioo (0:ℝ) 1, ∀ t > 0, deriv (u x) t = deriv (fun y => deriv (fun z => u z t) y) x + b x * deriv (fun y => u y t) x + l x * u x t)

def H2 : Prop := ∀ (b l k f : ℝ → ℝ) (q : ℝ) (u : ℝ → ℝ → ℝ), (∀ x ∈ Set.Icc (0:ℝ) 1, u x 0 = f x)

def H3 : Prop := ∀ (b l k f : ℝ → ℝ) (q : ℝ) (u : ℝ → ℝ → ℝ), (∀ t > 0, derivWithin (fun x => u x t) (Set.Ici 0) 0 = q*u 0 t)

def H4 : Prop := ∀ (b l k f : ℝ → ℝ) (q : ℝ) (u : ℝ → ℝ → ℝ), (∀ t > 0, u 1 t = ∫ y in (0:ℝ)..1, k y*u y t)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_195304.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_195304_R1
