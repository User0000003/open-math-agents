import OMAStatements.S_mo_365853

-- Reduction mo-365853.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_365853_R1

open OMA.S_mo_365853

def H1 : Prop := (∀ (ι Z : Type*) [Fintype ι] [DecidableEq ι] [DecidableEq Z]
      (rates : Rates Z) (encode : Z → ℝ) (x : ι → Z) (ms : List (Mark ι Z)) (i : ι),
      encode (ms.foldl (step rates) x i) = encode (x i) + jumpSum rates encode i x ms)

def H2 : Prop := (∀ (ι Z : Type*) [Fintype ι] [DecidableEq ι] [DecidableEq Z]
      (rates : Rates Z) (encode : Z → ℝ), Function.Injective encode →
      ∀ (x y : ι → Z) (ms : List (Mark ι Z)),
        follows rates encode ms x y ↔ ms.foldl (step rates) x = y)

def H3 : Prop := (∀ (ι Z : Type*) [Fintype ι] [DecidableEq ι] [DecidableEq Z]
      (rates : Rates Z) (x : ι → Z) (f : (ι → Z) → ℝ) (t M : ℝ) (i : ι) (j : Z),
      0 ≤ rates t (x i) j (empirical x) → rates t (x i) j (empirical x) ≤ M →
      (∫ u in Ico 0 M, (f (step rates x ⟨t, i, j, u⟩) - f x)) =
        rates t (x i) j (empirical x) * (f (Function.update x i j) - f x))

def H4 : Prop := (∀ (ι Z : Type*) [Fintype ι] [Fintype Z] [DecidableEq ι] [DecidableEq Z]
      (rates : Rates Z) (x : ι → Z) (f : (ι → Z) → ℝ) (t M : ℝ),
      (∀ i j, 0 ≤ rates t (x i) j (empirical x)) →
      (∀ i j, rates t (x i) j (empirical x) ≤ M) →
      (∑ i, ∑ j, ∫ u in Ico 0 M, (f (step rates x ⟨t, i, j, u⟩) - f x)) =
        ∑ i, ∑ j, rates t (x i) j (empirical x) * (f (Function.update x i j) - f x)) ∧ (∀ r : ℝ, evenPoissonMass r = (1 + Real.exp (-2 * r)) / 2) ∧ (∀ (x : Bool → Fin 4) (ms : List (Mark Bool (Fin 4))),
      empirical (ms.foldl (step exampleRates) x) 3 = empirical x 3) ∧ (∀ (t : ℝ) (state fast : Bool),
      exampleRates t (exampleConfiguration state fast false) (exampleConfiguration (!state) fast false)
        (empirical (exampleConfiguration state fast)) = latentRate fast ∧
      (∀ j, exampleRates t (exampleConfiguration state fast true) j
        (empirical (exampleConfiguration state fast)) = 0)) ∧ (∀ b : Bool, 0 < twoStepMass b) ∧ (conditionalExit false = 499 / 1740 ∧ conditionalExit true = 91 / 300 ∧
      conditionalExit false ≠ conditionalExit true) ∧ (¬ ∃ p : ℝ, ∀ b : Bool, threeStepMass b = twoStepMass b * p) ∧ (∀ δ : ℝ, 0 < δ → ∀ (t : ℝ) (i j : Fin 4), i ≠ j →
      ∀ h : Fin 4 → ℕ, 0 < perturbedRates δ t i j h) ∧ (∀ (two three : ℝ → Bool → ℝ),
      (∀ b, ContinuousAt (fun ε => two ε b) 0) →
      (∀ b, ContinuousAt (fun ε => three ε b) 0) →
      two 0 = twoStepMass → three 0 = threeStepMass →
      ∃ δ > 0, ∀ ε ∈ Ioo 0 δ,
        (∀ b, 0 < two ε b) ∧ (¬ ∃ p : ℝ, ∀ b, three ε b = two ε b * p))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_365853.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_365853_R1
