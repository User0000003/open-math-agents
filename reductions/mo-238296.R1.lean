import OMAStatements.S_mo_238296

-- Reduction mo-238296.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_238296_R1

open OMA.S_mo_238296

def H1 : Prop := (∀ (I : Type) [Fintype I], ∃ c : Op I, ∀ (n : ℕ) (x : X I n),
    H c x (fun _ => 0) = x ∧ H c x (fun _ => 1) = (fun _ => c) ∧
    ∀ (m : ℕ) (f : Fin m → Fin n) (p : Fin n → Fin 2), pull f (H c x p) = H c (pull f x) (pull f p))

def H2 : Prop := (∀ (I : Type) (n : ℕ) (x : X I (n+1)) (f : I ≃ I), (∀ t, relabel f (x t) = x t) → f = Equiv.refl I)

def H3 : Prop := (∀ (I : Type) (J : I → Type) (m n : ℕ) (f : Fin m → Fin n) (a : X I n) (b : ∀ i, X (J i) n),
    pull f (substX a b) = substX (pull f a) (fun i => pull f (b i)))

def H4 : Prop := (∀ (I K L : Type) (f : K ≃ I) (g : L ≃ K) (a : Op I),
    relabel (Equiv.refl I) a = a ∧ relabel g (relabel f a) = relabel (g.trans f) a) ∧ (∀ (I : Type) (a : Op I) (i : I) (u : ℕ), comp unit (fun _ => a) (⟨(),i⟩,u) = a (i,u) ∧ comp a (fun _ => unit) (⟨i,()⟩,u) = a (i,u)) ∧ (∀ (I : Type) (J : I → Type) (K : (s : Sigma J) → Type) (a : Op I) (b : ∀ i, Op (J i)) (c : ∀ s, Op (K s)) (i : I) (j : J i) (k : K ⟨i,j⟩) (u : ℕ),
    comp (comp a b) c (⟨⟨i,j⟩,k⟩,u) = comp a (fun i => comp (b i) (fun j => c ⟨i,j⟩)) (⟨i,⟨j,k⟩⟩,u)) ∧ (∀ (I L : Type) (J : I → Type) (M : L → Type) (f : L ≃ I) (g : ∀ l, M l ≃ J (f l)) (a : Op I) (b : ∀ i, Op (J i)) (l : L) (m : M l) (u : ℕ),
    comp (relabel f a) (fun l => relabel (g l) (b (f l))) (⟨l,m⟩,u) = comp a b (⟨f l,g l m⟩,u))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_238296.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_238296_R1
