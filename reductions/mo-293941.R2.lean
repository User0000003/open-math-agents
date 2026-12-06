import OMAStatements.S_mo_293941

-- Reduction mo-293941.R2: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_293941_R2

open OMA.S_mo_293941

def H1 : Prop := ∀ (d : ℕ) (p : ℝ), 1≤p →
    (∀ (x : X d) (y : ℝ), (x ∈ patch p ∧ y=height p x) ↔
      (0<y ∧ (∀ i, 0<x i ∧ x i<y) ∧ y^p+∑ i,(x i)^p=1))

def H2 : Prop := ∀ (d : ℕ) (p : ℝ), (∀ x ∈ patch (d:=d) p, ∀ i, slope p x i = -((x i/height p x)^(p-1)))

def H3 : Prop := ∀ (d : ℕ) (p : ℝ), (∀ x : X d, weight p x ∈ Icc 0 (sqrt (d+1)))

def H4 : Prop := ∀ (d : ℕ) (p : ℝ), (∀ i : Fin d, volume {x : X d | x i=0 ∨ (0<x i ∧ (x i)^p=residual p x)}=0) ∧ (∀ N : ℕ, 0<N →
      (∫ sample, estimate (d:=d) (N:=N) p sample ∂Measure.pi (fun _ => cube d)) = area d p ∧
      variance (estimate (N:=N) p) (Measure.pi (fun _ => cube d)) ≤
        (copies d)^2*(d+1)/(4*N))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_293941.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_293941_R2
