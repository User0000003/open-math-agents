import OMAStatements.S_mo_272053

-- Reduction mo-272053.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_272053_R1

open OMA.S_mo_272053

def H1 : Prop := ∀ (m k : ℕ) (V : Set (E m × E k)) (C : Set (E m × E k)), IsOpen V → IsCompact C → C ⊆ V →
    ∀ (J : E m × E k → ℂ) (S : E m × E k → ℝ) (φ : E m × E k → ℂ),
    ContDiffOn ℝ ∞ J V → ContDiffOn ℝ ∞ S V → ContDiffOn ℝ ∞ φ V →
    (∀ z ∈ V \ C, φ z = 0) →
    ∀ h : ℝ,
      ContDiff ℝ ∞ (amplitude V J S φ h)

def H2 : Prop := ∀ (m k : ℕ) (V : Set (E m × E k)) (C : Set (E m × E k)), tsupport (amplitude V J S φ h) ⊆ C

def H3 : Prop := ∀ (m k : ℕ) (V : Set (E m × E k)) (C : Set (E m × E k)), ∀ (a : E m) (b : E k),
        Integrable (fun p => amplitude V J S φ h (a,p) * kernel b h p)

def H4 : Prop := ∀ (m k : ℕ) (V : Set (E m × E k)) (C : Set (E m × E k)), (∫ p, amplitude V J S φ h (a,p) * kernel b h p) =
          ∫ p in {p | (a,p) ∈ V},
            J (a,p) * Complex.exp (Complex.I * ↑(h * S (a,p))) * φ (a,p) * kernel b h p

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_272053.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_272053_R1
