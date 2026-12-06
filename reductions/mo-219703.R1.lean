import OMAStatements.S_mo_219703

-- Reduction mo-219703.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_219703_R1

open OMA.S_mo_219703

def H1 : Prop := (∀ (V E : Type*) [DecidableEq V] [Fintype V] (G : EdgeData V E) (k : ℝ), 0 ≤ k →
      (laplacian G).PosSemidef ∧ (∀ i : V, (coordinateMatrix i).PosSemidef) ∧
      ((∃ x : V → ℝ, (∀ i, quadratic (coordinateMatrix i) x ≤ 1) ∧
          Real.log (1+4*k) ≤ oneTerm (0 : Matrix V V ℝ) x - oneTerm (laplacian G) x) ↔
        ∃ b, k ≤ cut G b))

def H2 : Prop := (∀ (V E : Type*) (G : EdgeData V E) (x : V → ℝ),
      liftedEnergy G (fun i j => x i * x j) = energy G x)

def H3 : Prop := (triangleCertificate.PosSemidef ∧ (∀ i, triangleCertificate i i = 1) ∧
      liftedEnergy triangle triangleCertificate = 9)

def H4 : Prop := ((∀ x, inBox x → energy triangle x ≤ 8) ∧
      (∃ x, inBox x ∧ energy triangle x = 8))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_219703.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_219703_R1
