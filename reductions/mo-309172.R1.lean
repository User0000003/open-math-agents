import OMAStatements.S_mo_309172

-- Reduction mo-309172.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_309172_R1

open OMA.S_mo_309172

def H1 : Prop := (∀ (V E : Type) (R : Inc V E), tr (tr R) = R)

def H2 : Prop := (∀ (V E W F : Type) (R : Inc V E) (Q : Inc W F),
      tr (prod R Q) = prod (tr R) (tr Q))

def H3 : Prop := (∀ (V E : Type) (R : Inc V E) (A B : Set V) (C D : Set E),
      cut (tr R) D C B A = (cut R A B C D).map (fun p => (tr p.2, tr p.1)))

def H4 : Prop := (∀ (V E : Type) (R : Inc V E) (A : Set V) (C : Set E),
      NoCross R Aᶜ C ↔ C ⊆ inside R A) ∧ (∀ (V E : Type) (R : Inc V E) (A : Set V),
      let C := inside R A
      cut R A Aᶜ C Cᶜ = some (part R A C, part R Aᶜ Cᶜ) ∧
      Cᶜ = neighbors (tr R) Aᶜ ∧
      (∀ D : Set E, NoCross (tr R) Dᶜ Aᶜ ↔ neighbors (tr R) Aᶜ ⊆ D) ∧
      cut (tr R) Cᶜ C Aᶜ A = some (tr (part R Aᶜ Cᶜ), tr (part R A C)))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_309172.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_309172_R1
