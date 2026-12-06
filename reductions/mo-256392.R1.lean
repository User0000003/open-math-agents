import OMAStatements.S_mo_256392

-- Reduction mo-256392.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_256392_R1

open OMA.S_mo_256392

def H1 : Prop := (∃ F : Type u ⥤ Endo.{u}, Nonempty (F ⊣ U))

def H2 : Prop := ∀ (F : Type u ⥤ Endo.{u}) (adj : F ⊣ U),
      Function.Bijective (Monad.comparison adj).obj

def H3 : Prop := (Monad.comparison adj).Full

def H4 : Prop := (Monad.comparison adj).Faithful

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_256392.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_256392_R1
