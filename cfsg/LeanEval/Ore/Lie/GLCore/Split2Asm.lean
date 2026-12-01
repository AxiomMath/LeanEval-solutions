module

public import LeanEval.Ore.Lie.GLCore.Split2Frame
public import LeanEval.Ore.Lie.GLCore.Split2Biorth
public import LeanEval.Ore.Lie.GLCore.Split2Rank

/-!
# split_two: from a frame to biorthogonal data (hypotheses of `splitData_of_biorth`)
-/

public section

namespace CFSG.LeanEval.Ore.GLCore

open Matrix

variable {K : Type*} [Field K]

theorem split2_biorth_of_frame [Finite K] (hK : Nat.card K = 2) (n : ℕ)
    (A Ai : Matrix (Fin (3 + n)) (Fin (3 + n)) K) (hA : A * Ai = 1)
    (c0 r0 : Fin (3 + n) → K) (x : Fin 3 → (Fin (3 + n) → K)) (u : Fin 2 → (Fin (3 + n) → K))
    (h : IsFrame2 A Ai c0 r0 x u) :
    ∃ (Xm : Matrix (Fin (3 + n)) (Fin 3) K) (Lm : Matrix (Fin 3) (Fin (3 + n)) K)
      (Y : Matrix (Fin (3 + n)) (Fin n) K) (Z : Matrix (Fin n) (Fin (3 + n)) K),
      Lm * Xm = 1 ∧ Lm * (A - 1) * Xm = 0 ∧ Lm * Y = 0 ∧ Z * Y = 1 ∧ Z * Xm = 0 ∧
      Y * Z + Xm * Lm = 1 ∧ (A - 1) * Xm ≠ 0 ∧ Lm * (A - 1) * Y ≠ 0 ∧ Lm *ᵥ c0 ≠ 0 ∧
      r0 ᵥ* Xm ≠ 0 ∧
      (Z * A * Y - (Z * A * Xm) * (Lm * A * Y) = 1 ∨
        2 ≤ (Z * A * Y - (Z * A * Xm) * (Lm * A * Y) - 1).rank) := by
  obtain ⟨hF1, hF2, ⟨j0, hj0⟩, hc0, ⟨v0, hv0⟩, ⟨j1, hj1⟩⟩ := h
  have h' : IsFrame2 A Ai c0 r0 x u := ⟨hF1, hF2, ⟨j0, hj0⟩, hc0, ⟨v0, hv0⟩, ⟨j1, hj1⟩⟩
  obtain ⟨L, hLx, hLE, hLc, hLt⟩ := exists_functionals x (frameE A x u) c0 ((A - 1) *ᵥ v0)
    (frame_indep h') (frame_disjoint h') hc0 hv0
  obtain ⟨Y, Z, hLY, hZY, hZX, hYZ⟩ := s2_exists_YZ n L x hLx
  set Lm := LinearMap.toMatrix' L with hLmdef
  have hLm : ∀ v, Lm *ᵥ v = L v := fun v => by
    rw [hLmdef, ← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']
  have hTx : ∀ j, (A - 1) *ᵥ x j ∈ frameE A x u := fun j =>
    Submodule.subset_span ⟨Sum.inl j, rfl⟩
  have hu : ∀ i, u i ∈ frameE A x u := fun i => Submodule.subset_span ⟨Sum.inr i, rfl⟩
  have h1 : Lm * colMat x = 1 := by
    rw [Matrix.ext_iff_mulVec]; intro a
    rw [← Matrix.mulVec_mulVec, hLm, L_colMat L x hLx, Matrix.one_mulVec]
  have h2 : Lm * (A - 1) * colMat x = 0 := by
    rw [Matrix.ext_iff_mulVec]; intro a
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hLm, colMat_mulVec, Matrix.mulVec_sum,
      map_sum, Matrix.zero_mulVec]
    apply Finset.sum_eq_zero
    intro j _
    rw [Matrix.mulVec_smul, map_smul, hLE _ (hTx j), smul_zero]
  have hv : v0 = Y *ᵥ (Z *ᵥ v0) + colMat x *ᵥ (Lm *ᵥ v0) := by
    have := congrArg (fun M => M *ᵥ v0) hYZ
    simp only [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.mulVec_mulVec] at this ⊢
    exact this.symm
  have h3 : (A - 1) * colMat x ≠ 0 := by
    intro hh
    apply hj0
    have := congrArg (fun M => M *ᵥ (Pi.single j0 1 : Fin 3 → K)) hh
    simp only [← Matrix.mulVec_mulVec, colMat_single, Matrix.zero_mulVec] at this
    exact this
  have h4 : Lm * (A - 1) * Y ≠ 0 := by
    intro hh
    apply hLt
    rw [← hLm]
    have e : Lm *ᵥ ((A - 1) *ᵥ v0) = (Lm * (A - 1) * Y) *ᵥ (Z *ᵥ v0) +
        (Lm * (A - 1) * colMat x) *ᵥ (Lm *ᵥ v0) := by
      conv_lhs => rw [hv]
      simp only [← Matrix.mulVec_mulVec, Matrix.mulVec_add]
    rw [e, hh, h2]; simp
  have h5 : Lm *ᵥ c0 ≠ 0 := by rw [hLm]; exact hLc
  have h6 : r0 ᵥ* colMat x ≠ 0 := by
    intro hh
    apply hj1
    have := congrFun hh j1
    simpa [colMat, Matrix.vecMul, dotProduct] using this
  have cert : ∀ c : Fin 2 → K, c ≠ 0 →
      (Z * (Ai - 1) * Y) *ᵥ (Z *ᵥ (∑ i, c i • u i)) ≠ 0 := by
    intro c hc hz
    set w := ∑ i, c i • u i with hw
    have hwE : w ∈ frameE A x u := Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hu i)
    have hLw : Lm *ᵥ w = 0 := by rw [hLm]; exact hLE _ hwE
    have hYw : Y *ᵥ (Z *ᵥ w) = w := by
      have := congrArg (fun M => M *ᵥ w) hYZ
      simp only [Matrix.add_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec, hLw,
        Matrix.mulVec_zero, add_zero] at this
      exact this
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hYw] at hz
    apply hF2 c hc
    set m := (Ai - 1) *ᵥ w with hm
    have hmm : m = colMat x *ᵥ (Lm *ᵥ m) := by
      have := congrArg (fun M => M *ᵥ m) hYZ
      simp only [Matrix.add_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec, hz,
        Matrix.mulVec_zero, zero_add] at this
      exact this.symm
    rw [hmm, colMat_mulVec]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  refine ⟨colMat x, Lm, Y, Z, h1, h2, ?_, hZY, hZX, hYZ, h3, h4, h5, h6, Or.inr ?_⟩
  · rw [hLmdef]; exact hLY
  · refine schur_rank_ge_two hK A Ai hA (colMat x) Lm Y Z h1 h2 ?_ hZY hYZ (Z *ᵥ u 0) (Z *ᵥ u 1) ?_ ?_ ?_
    · rw [hLmdef]; exact hLY
    · simpa [Fin.sum_univ_two] using cert ![1, 0] (by intro hh; simpa using congrFun hh 0)
    · simpa [Fin.sum_univ_two] using cert ![0, 1] (by intro hh; simpa using congrFun hh 1)
    · rw [← Matrix.mulVec_add]
      simpa [Fin.sum_univ_two] using cert ![1, 1] (by intro hh; simpa using congrFun hh 0)

end CFSG.LeanEval.Ore.GLCore
