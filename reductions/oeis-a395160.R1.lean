import OMAStatements.S_oeis_a395160

-- Reduction oeis-a395160.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_oeis_a395160_R1

open OMA.S_oeis_a395160

def H1 : Prop := ∀ n : ℕ, 0<n →
    blocks n=regionCount n

def H2 : Prop := ∀ n : ℕ, ∀ k : ℕ, 1≤k → k≤blocks n →
    (∃ z : ℕ,row n k=(z:ℚ))

def H3 : Prop := ∀ n : ℕ, row n k=((oddWeight n k:ℚ)+oddWeight n (regionCount n+1-k))/2

def H4 : Prop := ∀ n : ℕ, row n k=symmetricPart n k/(scale n:ℚ) ∧ row n k=symmetricPart n k*(∑ d∈oddDiv n,(d:ℚ))/(∑ d∈n.divisors,(d:ℚ)) ∧ symmetricPart n k=∑ d∈(oddDiv n).filter (fun d => rank n d=k),((cells n d).card:ℚ)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a395160.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_oeis_a395160_R1
