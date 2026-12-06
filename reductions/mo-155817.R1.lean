import OMAStatements.S_mo_155817

-- Reduction mo-155817.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_155817_R1

open OMA.S_mo_155817

def H1 : Prop := ∀ (A B : Bi) (F G : A ⟶ B)
    (H : ∀ X : D, A.obj X → (sq ⟶ X) → B.obj X), (∃ T : cyl A ⟶ B, (∀ X a t, T.app X (a,t) = H X a t) ∧
      (∀ X a, T.app X (a, vertex 0 X) = F.app X a) ∧
      (∀ X a, T.app X (a, vertex 1 X) = G.app X a)) ↔
    (∀ p p' q (f : p ⟶ p') (a : A.obj (p,q)) (t : sq ⟶ (p,q)),
      H (p',q) (A.map (f,𝟙 q) a) (t ≫ (f,𝟙 q)) = B.map (f,𝟙 q) (H (p,q) a t))

def H2 : Prop := ∀ (A B : Bi) (F G : A ⟶ B)
    (H : ∀ X : D, A.obj X → (sq ⟶ X) → B.obj X), (∀ p q q' (g : q ⟶ q') (a : A.obj (p,q)) (t : sq ⟶ (p,q)),
      H (p,q') (A.map (𝟙 p,g) a) (t ≫ (𝟙 p,g)) = B.map (𝟙 p,g) (H (p,q) a t))

def H3 : Prop := ∀ (A B : Bi) (F G : A ⟶ B)
    (H : ∀ X : D, A.obj X → (sq ⟶ X) → B.obj X), (∀ X a, H X a (vertex 0 X) = F.app X a)

def H4 : Prop := ∀ (A B : Bi) (F G : A ⟶ B)
    (H : ∀ X : D, A.obj X → (sq ⟶ X) → B.obj X), (∀ X a, H X a (vertex 1 X) = G.app X a)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_155817.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_155817_R1
