import OMAStatements.S_mo_248693

-- Reduction mo-248693.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_248693_R1

open OMA.S_mo_248693

def H1 : Prop := (∀ n : ℕ, ∀ A B : Mat n, (∃ X : Mat n,equation A X=B) ↔
      ∃ G : Fin n → Mat n, (∀ k,gramCode (G k)) ∧
        ∀ i j,B i j=∑ k,(A i k+A k j)*G k i j)

def H2 : Prop := ∀ n : ℕ, ∀ A B : Mat n, goodWeight A → B.PosDef →
      lowerPositive (solve n A B)

def H3 : Prop := equation A (solve n A B)=B

def H4 : Prop := ∀ X : Mat n, lowerPositive X → equation A X=B → X=solve n A B

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_248693.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_248693_R1
