module

public import LeanEval.Ore.Lie.PSL.SmallField.SplitVec
public import LeanEval.Ore.Lie.PSL.SmallField.SplitRank2
public import LeanEval.Ore.Lie.PSL.SmallField.RankLemma
public import LeanEval.Ore.Lie.PSL.SmallField.SplitRank3
public import LeanEval.Ore.Lie.PSL.SmallField.SplitSmall

public section

namespace CFSG.LeanEval.Ore.F2

open Matrix

universe u

variable {K : Type u} [Field K]

/-- **Open (rank `M ≥ 3`)**: the vector-level splitting lemma when `rank (A - 1) ≥ 3`.
Sketch: choose `l` with `l c0 = 1`, `l ∘ M ∉ {0, r0}` (and `l|ker M ≠ 0` if rank 3), then `u` in the
affine space `{l = 1, r0 = 1, l M = 0}` outside `ker M`. -/
theorem split_vec_ge3 [Fintype K] (hK : Fintype.card K = 2) (k : ℕ) (hk : 2 ≤ k)
    (A : Matrix (Fin (k + 2)) (Fin (k + 2)) K) (hA : Good A) (hrk : 3 ≤ Matrix.rank (A - 1))
    (c0 r0 : Fin (k + 2) → K) (hc : c0 ≠ 0) (hr : r0 ≠ 0) :
    ∃ u l : Fin (k + 2) → K, l ⬝ᵥ u = 1 ∧ r0 ⬝ᵥ u = 1 ∧ l ⬝ᵥ c0 = 1 ∧
      (A - 1) *ᵥ u ≠ 0 ∧ l ⬝ᵥ ((A - 1) *ᵥ u) = 0 ∧
      (∃ x, l ⬝ᵥ x = 0 ∧ l ⬝ᵥ ((A - 1) *ᵥ x) ≠ 0) ∧
      ((∃ x1 x2, l ⬝ᵥ x1 = 0 ∧ l ⬝ᵥ x2 = 0 ∧ dlt A u l x1 ≠ 0 ∧ dlt A u l x2 ≠ 0 ∧
        dlt A u l x1 ≠ dlt A u l x2) ∨ (k = 2 ∧ ∀ x, l ⬝ᵥ x = 0 → dlt A u l x = 0)) := by
  exact split_vec_rank3 hK k hk A hA.1 c0 r0 hc hr hrk

/-- **Open (rank `M = 2`, dimension 4 and 5)**. -/
theorem split_vec_small [Fintype K] (hK : Fintype.card K = 2) (k : ℕ) (hk : 2 ≤ k) (hk' : k ≤ 3)
    (A : Matrix (Fin (k + 2)) (Fin (k + 2)) K) (hA : Good A) (hrk : Matrix.rank (A - 1) = 2)
    (c0 r0 : Fin (k + 2) → K) (hc : c0 ≠ 0) (hr : r0 ≠ 0) :
    ∃ u l : Fin (k + 2) → K, l ⬝ᵥ u = 1 ∧ r0 ⬝ᵥ u = 1 ∧ l ⬝ᵥ c0 = 1 ∧
      (A - 1) *ᵥ u ≠ 0 ∧ l ⬝ᵥ ((A - 1) *ᵥ u) = 0 ∧
      (∃ x, l ⬝ᵥ x = 0 ∧ l ⬝ᵥ ((A - 1) *ᵥ x) ≠ 0) ∧
      ((∃ x1 x2, l ⬝ᵥ x1 = 0 ∧ l ⬝ᵥ x2 = 0 ∧ dlt A u l x1 ≠ 0 ∧ dlt A u l x2 ≠ 0 ∧
        dlt A u l x1 ≠ dlt A u l x2) ∨ (k = 2 ∧ ∀ x, l ⬝ᵥ x = 0 → dlt A u l x = 0)) := by
  exact split_vec_small_proof hK k hk hk' A hA hrk c0 r0 hc hr

/-- The vector-level splitting lemma. -/
theorem split_vec [Fintype K] (hK : Fintype.card K = 2) (k : ℕ) (hk : 2 ≤ k)
    (A : Matrix (Fin (k + 2)) (Fin (k + 2)) K) (hA : Good A)
    (c0 r0 : Fin (k + 2) → K) (hc : c0 ≠ 0) (hr : r0 ≠ 0) :
    ∃ u l : Fin (k + 2) → K, l ⬝ᵥ u = 1 ∧ r0 ⬝ᵥ u = 1 ∧ l ⬝ᵥ c0 = 1 ∧
      (A - 1) *ᵥ u ≠ 0 ∧ l ⬝ᵥ ((A - 1) *ᵥ u) = 0 ∧
      (∃ x, l ⬝ᵥ x = 0 ∧ l ⬝ᵥ ((A - 1) *ᵥ x) ≠ 0) ∧
      ((∃ x1 x2, l ⬝ᵥ x1 = 0 ∧ l ⬝ᵥ x2 = 0 ∧ dlt A u l x1 ≠ 0 ∧ dlt A u l x2 ≠ 0 ∧
        dlt A u l x1 ≠ dlt A u l x2) ∨ (k = 2 ∧ ∀ x, l ⬝ᵥ x = 0 → dlt A u l x = 0)) := by
  have h2 := rank_ge_two A (by omega) hA
  by_cases h3 : 3 ≤ Matrix.rank (A - 1)
  · exact split_vec_ge3 hK k hk A hA h3 c0 r0 hc hr
  · have hr2 : Matrix.rank (A - 1) = 2 := by omega
    by_cases hk4 : 4 ≤ k
    · exact split_vec_rank2 hK k hk4 A hr2 c0 r0 hc hr
    · exact split_vec_small hK k hk (by omega) A hA hr2 c0 r0 hc hr

/-- The Schur-complement splitting lemma. -/
theorem split_exists [Fintype K] (hK : Fintype.card K = 2) (k : ℕ) (hk : 2 ≤ k)
    (A : Matrix (Fin (k + 2)) (Fin (k + 2)) K) (hA : Good A)
    (c0 r0 : Fin (k + 2) → K) (hc : c0 ≠ 0) (hr : r0 ≠ 0) :
    ∃ (T Ti : Matrix (Fin (k + 2)) (Fin (k + 2)) K) (r c : Fin (k + 1) → K)
      (D' : Matrix (Fin (k + 1)) (Fin (k + 1)) K),
      T * Ti = 1 ∧ Ti * T = 1 ∧ T * A * Ti = rblk 1 r c (D' + vecMulVec c r) ∧
      (T *ᵥ c0) 0 = 1 ∧ (r0 ᵥ* Ti) 0 = 1 ∧ c ≠ 0 ∧ r ≠ 0 ∧ Good D' := by
  obtain ⟨u, l, h1, h2, h3, h4, h5, h6, h7⟩ := split_vec hK k hk A hA c0 r0 hc hr
  exact split_of_vec hK k A hA.1 c0 r0 u l h1 h2 h3 h4 h5 h6 h7

end CFSG.LeanEval.Ore.F2
