import OMAStatements.S_mo_177983

-- Reduction mo-177983.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_177983_R1

open OMA.S_mo_177983

def H1 : Prop := ∀ (K : Type) [Field K] [IsAlgClosed K] [CharZero K], dominant (@f K _)

def H2 : Prop := ∀ (K : Type) [Field K] [IsAlgClosed K] [CharZero K], dominant (@g K _)

def H3 : Prop := ∀ (K : Type) [Field K] [IsAlgClosed K] [CharZero K], f (0:K) 0 = g 0 0

def H4 : Prop := ∀ (K : Type) [Field K] [IsAlgClosed K] [CharZero K], (∀ s t : K, ∃ a b c d : K,
    f (TrivSqZeroExt.inr a : TrivSqZeroExt K K) (.inr b) + g (.inr c) (.inr d) = (.inr s, .inr t)) ∧ (let a : MvPolynomial (Fin 4) K := X 0; let b := (X 1 : MvPolynomial (Fin 4) K); let c := (X 2 : MvPolynomial (Fin 4) K); let d := (X 3 : MvPolynomial (Fin 4) K);
   ∀ P : Ideal (MvPolynomial (Fin 4) K), P.IsPrime → (f a b).1 - (g c d).1 ∈ P → (f a b).2 - (g c d).2 ∈ P → P ≤ RingHom.ker (eval (fun _ => (0:K))) → (f a b).1 ∈ P ∧ (f a b).2 ∈ P)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_177983.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_177983_R1
