import OMAStatements.S_mo_272622

-- Reduction mo-272622.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_272622_R1

open OMA.S_mo_272622

def H1 : Prop := (∀ s : State, 0 < weight s)

def H2 : Prop := weight base + (∑' n : ℕ, (weight (leaf n) + weight (hub n))) = 1

def H3 : Prop := ∀ V : State → ℝ,
    (∀ s t : State, 0 ≤ kernel V s t)

def H4 : Prop := (∀ s : State, HasSum (kernel V s) 1) ∧ (∀ s t : State, weight s * kernel V s t = weight t * kernel V t s) ∧ (∀ t : State, HasSum (fun s => weight s * kernel V s t) (weight t)) ∧ (∀ f : State → ℝ, ∀ s : State,
      HasSum (fun t => kernel V s t * f t) (kernelMean V f s)) ∧ (∀ s : State, 0 < kernel V s s) ∧ (∀ s t : State, ∃ k, Reach (kernel V) k s t) ∧ KernelSmall (kernel V) {base} ∧ (∀ s : State, 1 ≤ witnessW V s ∧
      kernelMean V (witnessW V) s ≤
        (191 / 192) * witnessW V s + if s = base then 7 / 192 else 0) ∧ (∀ C : Set State, KernelSmall (kernel V) C → ∃ bound : ℕ, ∀ s ∈ C, layer s ≤ bound) ∧ (∀ n : ℕ, V (orient V (leaf n)) ≤ kernelMean V V (orient V (leaf n))) ∧ ((∀ s, 1 ≤ V s) → ∀ (rho b : ℝ), rho < 1 → ∀ C : Set State, KernelSmall (kernel V) C →
      ¬ ∀ s, kernelMean V V s ≤ rho * V s + C.indicator (fun _ => b) s)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_272622.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_272622_R1
