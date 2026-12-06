import OMAStatements.S_mo_204215

-- Reduction mo-204215.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_204215_R1

open OMA.S_mo_204215

def H1 : Prop := (∀ (A M : Type) [Semigroup A] [AddCommGroup M] (n : ℕ)
      (φ : (Fin (n + 1) → A) → M) (a : Fin (n + 3) → A),
      hochschildCoboundary (hochschildCoboundary φ) a = 0)

def H2 : Prop := (∀ (A M : Type) [CommRing A] [AddCommGroup M] (n : ℕ)
      (φ : (Fin (n + 1) → A) → M) (a : Fin (n + 2) → A),
      hochschildCoboundary (unnormAntisym φ) a =
        ∑ τ : Equiv.Perm (Fin (n + 1)),
          ((Equiv.Perm.sign τ : ℤ) * (invAsc τ : ℤ)) •
            hochschildCoboundary φ (permTail τ a))

def H3 : Prop := (∀ (A : Type) [CommRing A] [Algebra ℂ A] (n : ℕ)
      (φ : (Fin (n + 1) → A) → ℂ) (a : Fin (n + 2) → A),
      hochschildCoboundary (antisym φ) a =
        ((n.factorial : ℂ)⁻¹) *
          ∑ τ : Equiv.Perm (Fin (n + 1)),
            ((Equiv.Perm.sign τ : ℤ) : ℂ) * (invAsc τ : ℂ) *
              hochschildCoboundary φ (permTail τ a))

def H4 : Prop := (∀ (A : Type) [CommRing A] [Algebra ℂ A] (n : ℕ)
      (φ : (Fin (n + 1) → A) → ℂ),
      ((∀ a, hochschildCoboundary φ a = 0) →
        ∀ a, hochschildCoboundary (antisym φ) a = 0) ∧
      (∀ a, antisym (hochschildCoboundary φ) a = 0))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_204215.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_204215_R1
