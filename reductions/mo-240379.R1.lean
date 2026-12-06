import OMAStatements.S_mo_240379

-- Reduction mo-240379.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_240379_R1

open OMA.S_mo_240379

def H1 : Prop := ∀ (R : Type u) [CommRing R] (I J : Ideal R), I ≤ J →
  ∀ n : ℕ,
    (HasProjectiveDimensionLE (ModuleCat.of R (R ⧸ I)) n →
      HasProjectiveDimensionLE (ModuleCat.of R (R ⧸ J)) (n + 1) →
      HasProjectiveDimensionLE (idealQuotient I J) n)

def H2 : Prop := ∀ (R : Type u) [CommRing R] (I J : Ideal R), (HasProjectiveDimensionLE (ModuleCat.of R (R ⧸ I)) (n + 1) →
      HasProjectiveDimensionLE (idealQuotient I J) n →
      HasProjectiveDimensionLE (ModuleCat.of R (R ⧸ J)) (n + 1))

def H3 : Prop := ∀ (R : Type u) [CommRing R] (I J : Ideal R), (HasProjectiveDimensionLE (idealQuotient I J) n →
      HasProjectiveDimensionLE (ModuleCat.of R (R ⧸ J)) n →
      HasProjectiveDimensionLE (ModuleCat.of R (R ⧸ I)) n)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_240379.main := by
  intro h1 h2 h3
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3⟩

end OMA.R_mo_240379_R1
