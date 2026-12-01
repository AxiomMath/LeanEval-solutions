module

public import LeanEval.Ore.Lie.PSU.Small.Cell1

/-!
# Cell lemma, core linear algebra for general index types (S-P1)
-/

public section

namespace CFSG.LeanEval.Ore.SUn.Cell

open Matrix

variable {K : Type} [Field K] {σ : K →+* K}

theorem adjM_reindex {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (e : ι ≃ κ) (M : Matrix ι ι K) :
    adjM σ (Matrix.reindexAlgEquiv K K e M) = Matrix.reindexAlgEquiv K K e (adjM σ M) := by
  ext i j; simp [adjM, Matrix.reindexAlgEquiv_apply]

theorem unitOf {n : Type} [Fintype n] [DecidableEq n] (a b : Matrix n n K) (h1 : a * b = 1)
    (h2 : b * a = 1) : IsUnit a := ⟨⟨a, b, h1, h2⟩, rfl⟩

/-- **Core.**  `B, D` square with `B^† D + D^† B = 0` and `(B; D)` injective: some skew-hermitian
`S` makes `D + S B` invertible. -/
theorem core {ι : Type} [Fintype ι] [DecidableEq ι]
    (hσ : ∀ x, σ (σ x) = x) (c : K) (hc0 : c ≠ 0) (hc : σ c = -c)
    (B D : Matrix ι ι K) (hskew : adjM σ B * D + adjM σ D * B = 0)
    (hfull : ∀ x : ι → K, B.mulVec x = 0 → D.mulVec x = 0 → x = 0) :
    ∃ S : Matrix ι ι K, adjM σ S = -S ∧ IsUnit (D + S * B) := by
  obtain ⟨V, U, e, hV, hU, hVBU⟩ := Matrix.exists_rank_normal_form B
  set rr := Matrix.reindexAlgEquiv K K e with hrr
  have hV1 : V * V⁻¹ = 1 := Matrix.mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 hV)
  have hV2 : V⁻¹ * V = 1 := Matrix.nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 hV)
  have hU1 : U * U⁻¹ = 1 := Matrix.mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 hU)
  have hU2 : U⁻¹ * U = 1 := Matrix.nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 hU)
  have a1 : adjM σ V * adjM σ V⁻¹ = 1 := by rw [← adjM_mul, hV2, adjM_one]
  have a2 : adjM σ V⁻¹ * adjM σ V = 1 := by rw [← adjM_mul, hV1, adjM_one]
  set B2 := V * B * U with hB2
  set D2 := adjM σ V⁻¹ * D * U with hD2
  have hN : rr B2 = Nrm K (Fin B.rank) (Fin (Fintype.card ι - B.rank)) := by
    rw [hVBU, hrr, Matrix.reindexAlgEquiv_apply, Nrm]
    ext i j; simp
  have hskew2 : adjM σ (rr B2) * rr D2 + adjM σ (rr D2) * rr B2 = 0 := by
    rw [adjM_reindex, ← map_mul, adjM_reindex, ← map_mul, ← map_add]
    have : adjM σ B2 * D2 + adjM σ D2 * B2 = adjM σ U * (adjM σ B * D + adjM σ D * B) * U := by
      simp only [hB2, hD2, adjM_mul, adjM_adjM hσ]
      simp only [Matrix.mul_assoc, Matrix.mul_add, Matrix.add_mul]
      rw [← Matrix.mul_assoc (adjM σ V), a1, Matrix.one_mul, ← Matrix.mul_assoc V⁻¹, hV2,
        Matrix.one_mul]
    rw [this, hskew]; simp
  have hfull2 : ∀ x : Fin B.rank ⊕ Fin (Fintype.card ι - B.rank) → K,
      (Nrm K _ _).mulVec x = 0 → (rr D2).mulVec x = 0 → x = 0 := by
    intro x h1 h2
    have key : ∀ y : ι → K, B2.mulVec y = 0 → D2.mulVec y = 0 → y = 0 := by
      intro y hy1 hy2
      have inj : ∀ M : Matrix ι ι K, IsUnit M → ∀ w, M.mulVec w = 0 → w = 0 := fun M hM w hw =>
        Matrix.mulVec_injective_iff_isUnit.2 hM (by simpa using hw)
      have hUy : U.mulVec y = 0 := by
        apply hfull
        · apply inj V hV
          simpa [Matrix.mulVec_mulVec, Matrix.mul_assoc, hB2] using hy1
        · apply inj (adjM σ V⁻¹)
          · have : IsUnit (adjM σ V⁻¹ * adjM σ V) := by rw [a2]; exact isUnit_one
            exact (IsUnit.mul_iff.1 this).1
          · simpa [Matrix.mulVec_mulVec, Matrix.mul_assoc, hD2] using hy2
      exact inj U hU y hUy
    have hcomp : ∀ M : Matrix ι ι K, (rr M).mulVec x = (M.mulVec (x ∘ e)) ∘ e.symm := by
      intro M
      rw [hrr, Matrix.reindexAlgEquiv_apply, Matrix.reindex_apply]
      have := Matrix.submatrix_mulVec_equiv M x e.symm e.symm
      simpa using this
    have hx : x ∘ e = 0 := by
      apply key
      · have := hcomp B2
        rw [hN, h1] at this
        funext i
        have := congrFun this (e i); simpa using this.symm
      · have := hcomp D2
        rw [h2] at this
        funext i
        have := congrFun this (e i); simpa using this.symm
    funext j
    have := congrFun hx (e.symm j)
    simpa using this
  obtain ⟨S3, hS3, hS3u⟩ := core_normal hσ c hc0 hc (rr D2) (by rwa [hN] at hskew2) hfull2
  set S2 := rr.symm S3 with hS2
  have hrS2 : rr S2 = S3 := by simp [hS2]
  refine ⟨adjM σ V * S2 * V, ?_, ?_⟩
  · have : adjM σ S2 = -S2 := by
      apply rr.injective
      rw [← adjM_reindex, hrS2, hS3, map_neg, hrS2]
    simp only [adjM_mul, adjM_adjM hσ, this, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
  · have hu : IsUnit (D2 + S2 * B2) := by
      have : IsUnit (rr (D2 + S2 * B2)) := by
        rw [map_add rr D2 (S2 * B2), map_mul rr S2 B2, hrS2, hN]; exact hS3u
      simpa using this.map rr.symm
    have e : D + adjM σ V * S2 * V * B = adjM σ V * (D2 + S2 * B2) * U⁻¹ := by
      simp only [hD2, hB2, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (adjM σ V) (adjM σ V⁻¹), a1, Matrix.one_mul]
      simp only [Matrix.mul_assoc, hU1, Matrix.mul_one]
    have hfin : IsUnit (D + adjM σ V * S2 * V * B) := by
      rw [e]
      exact ((unitOf _ _ a1 a2).mul hu).mul (unitOf _ _ hU2 hU1)
    simpa [Matrix.mul_assoc] using hfin

end CFSG.LeanEval.Ore.SUn.Cell
