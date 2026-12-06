import OMAStatements.S_mo_285301

-- Reduction mo-285301.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_285301_R1

open OMA.S_mo_285301

def H1 : Prop := ∀ (n t a : ℕ) (G : Fin n → Finset (Fin n)), SimpleTriangleFree G → (∀ v, (G v).card ≤ 3) → IsIndependenceNumber G a →
    SimpleTriangleFree (neighbors t G)

def H2 : Prop := ∀ (n t a : ℕ) (G : Fin n → Finset (Fin n)), (∀ x, ((neighbors t G) x).card = t+3)

def H3 : Prop := ∀ (n t a : ℕ) (G : Fin n → Finset (Fin n)), Fintype.card (Output t G) =
      (t+1)*n + Fintype.card (Hole t G) * (2*(t+3)+1)

def H4 : Prop := ∀ (n t a : ℕ) (G : Fin n → Finset (Fin n)), IsIndependenceNumber (neighbors t G) ((t+1)*a + Fintype.card (Hole t G)*(t+3))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_285301.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_285301_R1
