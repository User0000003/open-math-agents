import OMAStatements.S_mo_289246

-- Reduction mo-289246.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_289246_R1

open OMA.S_mo_289246

def H1 : Prop := (∀ (k : ℕ) (_ : 0 < k) (d : Fin k → ℕ) (_ : ∀ i, 0 < d i),
    let ι := Equiv.Perm.sigmaCongrRightHom (fun i => Fin (d i))
    Function.Injective ι ∧ ι.range = flagGroup (fun x : (Σ i, Fin (d i)) => x.1))

def H2 : Prop := ∀ n : ℕ, 0 < n → borel n = ⊥

def H3 : Prop := (∀ w, cell n w = {w})

def H4 : Prop := (⋃ w, cell n w) = Set.univ

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_289246.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_289246_R1
