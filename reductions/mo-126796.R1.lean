import OMAStatements.S_mo_126796

-- Reduction mo-126796.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_126796_R1

open OMA.S_mo_126796

def H1 : Prop := (∀ (p : Point → Move → ℝ) (b : Point → ℝ), ∃! f, IsSolution p b f)

def H2 : Prop := (∀ (p : Point → Move → ℝ) (b f : Point → ℝ), IsSolution p b f → ∀ s,
      f s = ∑ w : Fin (height s) → Move, weight p (height s) s w * b (endpoint (height s) s w) ∧
      f s = ∑ z ∈ exits s, hit p s z * b z ∧
      (fun u : GridMatrix.Cell s => f u.val) =
        (1-GridMatrix.transition s p)⁻¹ *ᵥ GridMatrix.boundaryTerm s p b)

def H3 : Prop := (∀ (p : Point → Move → ℝ), (∀ s, GridWalk.interior s → ∀ m, 0≤p s m) →
      (∀ s, GridWalk.interior s → ∑ m,p s m=1) → ∀ s,
      (∀ z, 0≤hit p s z) ∧ (∑ z ∈ exits s,hit p s z)=1 ∧
      (∀ z ∈ exits s, ¬GridWalk.interior z) ∧
      ∀ b : Point → ℝ, (∀ z, ¬GridWalk.interior z → 0≤b z ∧ b z≤1) →
        0 ≤ solution p b s ∧ solution p b s≤1)

def H4 : Prop := (∀ (p : Move → ℝ) (b f : Point → ℝ), IsSolution (fun _ => p) b f →
      ∀ s, GridWalk.interior s →
        f s = ∑ d ∈ Iic s, GridGreen.green p d * GridGreen.lastStep p b (s-d)) ∧ (∀ (p : Move → ℝ) (j : ℕ) (d : Point),
      (GridGreen.stepPolynomial p ^ j).coeff d = ∑ k ∈ piAntidiag univ j,
        if GridGreen.displacement k = d then GridGreen.weight p k else 0) ∧ (∀ (c : ℝ) (a : ℝ × ℝ × ℝ), (∀ s, GridWalk.interior s →
      0 ≤ GridAffine.affine c a s ∧ GridAffine.affine c a s ≤ 1) → a=(0,0,0)) ∧ (∀ (top : Point), GridWalk.interior top → ∀ (c : ℝ) (a : ℝ × ℝ × ℝ) (l h : ℝ),
      (∀ s, GridAffine.inBox top s → l ≤ GridAffine.affine c a s ∧ GridAffine.affine c a s ≤ h) ↔
      (∀ s, GridAffine.corner top s → l ≤ GridAffine.affine c a s ∧ GridAffine.affine c a s ≤ h))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_126796.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_126796_R1
