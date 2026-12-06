import OMAStatements.S_mo_116700

-- Reduction mo-116700.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_116700_R1

open OMA.S_mo_116700

def H1 : Prop := ∀ n : ℕ, (∀ (V : Type) [AddCommGroup V] [Module ℝ V] (F : (Edges n → Bool) → V),
      (∀ x y, (signsMatrix x).charpoly = (signsMatrix y).charpoly → F x = F y) →
      (∀ (S : Finset (Edges n)) (v : Fin n), Odd (S ∩ cut v).card →
        walshCoefficient F S = 0) ∧
      (∀ (S : Finset (Edges n)) (p : Equiv.Perm (Fin n)),
        walshCoefficient F (S.image (Sym2.map p)) = walshCoefficient F S))

def H2 : Prop := ∀ n : ℕ, (∀ S : Finset (Edges n), walshCoefficient (fun x ↦ (signsMatrix x).det) S =
      determinantCoefficient S)

def H3 : Prop := ∀ n : ℕ, (∀ x : Edges n → ℝ, (realMatrix x).det =
      ∑ p : Equiv.Perm (Fin n), ((Equiv.Perm.sign p : ℤ) : ℝ) *
        ∏ e, (hermiteValue (occurrence p e) (x e) + if occurrence p e = 2 then 1 else 0))

def H4 : Prop := ∀ n : ℕ, (∀ (F : (Edges n → ℝ) → ℝ), Measurable F →
      (∀ x y, (realMatrix x).charpoly = (realMatrix y).charpoly → F x = F y) →
      ∀ (a : Edges n → ℕ) (v : Fin n), Odd (∑ e ∈ cut v, a e) →
        gaussianCoefficient F a = 0)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_116700.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_116700_R1
