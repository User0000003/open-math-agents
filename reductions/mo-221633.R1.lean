import OMAStatements.S_mo_221633

-- Reduction mo-221633.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_221633_R1

open OMA.S_mo_221633

def H1 : Prop := (∀ (h : ℕ) (a b : Coeffs h),
      decode (h+1) (multiply h a b).1 = decode h a * decode h b ∧
      (multiply h a b).2 + 8*2^h = 9*3^h)

def H2 : Prop := (∀ (d k m t : ℕ) (x w : ℕ → ℝ), 0 < k → k ≤ 4^d → m ≤ 2*4^d → t+k ≤ m →
      (∀ j < k, 0 ≤ w j) → 0 < (∑ j ∈ Finset.range k, w j) →
      let gs := buckets (groupCount d) (3^d) (inOrder x m)
      let f := charge k t w
      let half := (∑ j ∈ Finset.range k, w j) / 2
      let table := fun g => (groupTable (2*d+1) k w g).coeff (t+k-1)
      let out := chooseGroup f table gs half
      ∃ i, out.1 = some i ∧ t ≤ i ∧ i < t+k ∧
        lowerMedian x f (List.range m) half (x i) ∧ out.2 ≤ groupCount d + 3^d)

def H3 : Prop := (∀ d : ℕ, groupCount d * (9*3^(2*d+1)) + 4^d * (groupCount d + 3^d)
      ≤ 85 * 4^d * 3^d)

def H4 : Prop := (∀ (t r i : ℕ), triangleWeight t r i =
      (if t ≤ i ∧ i ≤ t+r then (i : ℤ) + 1 - t else 0) +
      (if t+r < i ∧ i ≤ t+2*r then (t : ℤ) + 2*r + 1 - i else 0)) ∧ (∀ (F : ℕ → ℕ → Moments) (labels : ℕ → ℕ) (h off : ℕ),
      consistent F h off (buildTree F labels h off)) ∧ (∀ (t r h off : ℕ) (tree : RankTree h) (x : ℕ → ℝ) (a : ℝ),
      consistent (fun _ => moments t r) h off tree →
      (positions tree).Pairwise (fun i j => x i ≤ x j) → 0 < a →
      a ≤ mass (fun i => (triangleWeight t r i : ℝ)) (positions tree) →
      let answer := rankSearch t r h tree a
      lowerMedian x (fun i => (triangleWeight t r i : ℝ)) (positions tree) a (x answer.1) ∧
        answer.2 = h) ∧ (∀ (h off rank : ℕ) (z : ℕ → Moments) (F : ℕ → ℕ → Moments) (tree : RankTree h),
      consistent F h off tree →
      let updated := rankWrite rank z h off tree
      consistent (fun p i => if p = rank then z i else F p i) h off updated.1 ∧
        positions updated.1 = positions tree ∧ updated.2 = h) ∧ (∀ (t r i : ℕ), i ≠ t → i ≠ t+r+1 → i ≠ t+2*r+1 →
      moments (t+1) r i = moments t r i)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_221633.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_221633_R1
