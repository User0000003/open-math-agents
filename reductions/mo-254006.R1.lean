import OMAStatements.S_mo_254006

-- Reduction mo-254006.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_254006_R1

open OMA.S_mo_254006

def H1 : Prop := (∀ p : ℝ, 1≤p → IsLeast (distances 2 p) (min ((2:ℝ)^(1/p)) ((2:ℝ)^(1-1/p))))

def H2 : Prop := (∀ m : ℕ, 0 < m → IsLeast (distances (m+1) 1) (2/(1+Real.sqrt m)))

def H3 : Prop := (∀ m : ℕ, 1 < m → sInf (distances (m+1) 1) < 1)

def H4 : Prop := (∀ m : ℕ, 0 < m → distances (m+1) 2 = {Real.sqrt 2}) ∧ (∀ (m : ℕ) (p : ℝ), 0 < m → 1≤p →
      2/(1+((m+1:ℕ):ℝ)^|1/p-1/2|) ≤ sInf (distances (m+1) p) ∧
      2/(1+(m:ℝ)^|1-p/2|)^(1/p) ∈ distances (m+1) p) ∧ (∀ p : ℝ, 1≤p → p≠2 → Filter.Tendsto
      (fun m : ℕ => ((m+1:ℕ):ℝ)^|1/p-1/2| * sInf (distances (m+1) p)) Filter.atTop (nhds 2) ∧
      Filter.Tendsto (fun m : ℕ => sInf (distances (m+1) p)) Filter.atTop (nhds 0))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_254006.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_254006_R1
