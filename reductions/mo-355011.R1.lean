import OMAStatements.S_mo_355011

-- Reduction mo-355011.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_355011_R1

open OMA.S_mo_355011

def H1 : Prop := ∀ m k j : ℕ, j ≤ m →
    (strideMatrix (2*m*k+j) (2*m)).charpoly = pathPoly (2*k)^(m-j)*pathPoly (2*k+1)^j

def H2 : Prop := ∀ m k j : ℕ, (j ≤ 2*m*k → (strideMatrix (2*m*k-j) (2*m)).charpoly = pathPoly (2*k)^(m-j)*pathPoly (2*k-1)^j)

def H3 : Prop := ∀ m k j : ℕ, (strideMatrix ((2*m+1)*k+j) (2*m+1)).charpoly =
      loopPoly k * pathPoly (2*k)^(m-j)*pathPoly (2*k+1)^j

def H4 : Prop := ∀ m k j : ℕ, (j ≤ (2*m+1)*k → (strideMatrix ((2*m+1)*k-j) (2*m+1)).charpoly =
      loopPoly k * pathPoly (2*k)^(m-j)*pathPoly (2*k-1)^j)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_355011.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_355011_R1
