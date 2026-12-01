module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# Shared lemmas for the split lemma (`split_two`, `split_three`)

* `rank_schur_sub_add`: exact rank formula `rank (S - μ) + d = rank (A - μ + μ P)` for the Schur
  complement `S` of the biorthogonal data of `splitData_of_biorth`, `P = Xm * Lm`.
-/

public section

namespace CFSG.LeanEval.Ore.GLCore

open Matrix

theorem finrank_prod_submodule {K M N : Type*} [Field K] [AddCommGroup M] [Module K M]
    [AddCommGroup N] [Module K N] [Module.Finite K M] [Module.Finite K N]
    (p : Submodule K M) (q : Submodule K N) :
    Module.finrank K ↥(p.prod q) = Module.finrank K p + Module.finrank K q := by
  let e : ↥(p.prod q) ≃ₗ[K] ↥p × ↥q :=
    { toFun := fun x => (⟨x.1.1, x.2.1⟩, ⟨x.1.2, x.2.2⟩)
      invFun := fun y => ⟨(y.1.1, y.2.1), y.1.2, y.2.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [e.finrank_eq, Module.finrank_prod]

theorem rank_fromBlocks_diag {K l l' m m' : Type*} [Field K] [Fintype l] [Fintype l'] [Fintype m]
    [Fintype m'] (A : Matrix m l K) (B : Matrix m' l' K) :
    (fromBlocks A 0 0 B).rank = A.rank + B.rank := by
  unfold Matrix.rank
  have key : (fromBlocks A 0 0 B).mulVecLin.range =
      Submodule.map (LinearEquiv.sumArrowLequivProdArrow m m' K K).symm.toLinearMap
        (A.mulVecLin.range.prod B.mulVecLin.range) := by
    ext y
    simp only [LinearMap.mem_range, Submodule.mem_map, Submodule.mem_prod]
    constructor
    · rintro ⟨x, rfl⟩
      refine ⟨(A.mulVecLin (x ∘ Sum.inl), B.mulVecLin (x ∘ Sum.inr)), ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩, ?_⟩
      ext i
      cases i <;> simp [Matrix.fromBlocks_mulVec, LinearEquiv.sumArrowLequivProdArrow]
    · rintro ⟨⟨a, b⟩, ⟨⟨u, rfl⟩, ⟨v, rfl⟩⟩, rfl⟩
      refine ⟨Sum.elim u v, ?_⟩
      ext i
      cases i <;> simp [Matrix.fromBlocks_mulVec, LinearEquiv.sumArrowLequivProdArrow]
  rw [key, LinearEquiv.finrank_map_eq (LinearEquiv.sumArrowLequivProdArrow m m' K K).symm,
    finrank_prod_submodule]

theorem rank_fromBlocks_one {K p q : Type*} [Field K] [Fintype p] [Fintype q] [DecidableEq p]
    [DecidableEq q] (a : Matrix p p K) (b : Matrix p q K) (c : Matrix q p K) :
    (fromBlocks a b c (1 : Matrix q q K)).rank = (a - b * c).rank + Fintype.card q := by
  have e1 : fromBlocks (1 : Matrix p p K) (-b) 0 (1 : Matrix q q K) * fromBlocks a b c (1 : Matrix q q K) *
      fromBlocks (1 : Matrix p p K) 0 (-c) (1 : Matrix q q K) = fromBlocks (a - b * c) 0 0 (1 : Matrix q q K) := by
    simp [fromBlocks_multiply, sub_eq_add_neg]
  have hL : IsUnit (fromBlocks (1 : Matrix p p K) (-b) 0 (1 : Matrix q q K)).det := by
    simp [det_fromBlocks_zero₂₁]
  have hR : IsUnit (fromBlocks (1 : Matrix p p K) 0 (-c) (1 : Matrix q q K)).det := by
    simp [det_fromBlocks_zero₁₂]
  have h1 := rank_mul_eq_left_of_isUnit_det _ (fromBlocks (1 : Matrix p p K) (-b) 0 (1 : Matrix q q K) * fromBlocks a b c 1) hR
  have h2 := rank_mul_eq_right_of_isUnit_det _ (fromBlocks a b c (1 : Matrix q q K)) hL
  rw [e1] at h1
  rw [← h2, ← h1, rank_fromBlocks_diag, rank_one]

/-- **Rank formula for the Schur complement.**  With the biorthogonal data of `splitData_of_biorth`
(`Lm Xm = 1`, `Lm (A-1) Xm = 0`, `Lm Y = 0`, `Z Y = 1`, `Z Xm = 0`, `Y Z + Xm Lm = 1`) and
`P = Xm * Lm` (projection onto `W = range Xm` along `V' = ker Lm`),
`rank (S - μ) + d = rank (A - μ + μ P)` for every scalar `μ`. -/
theorem rank_schur_sub_add {K : Type*} [Field K] (d n : ℕ) (A : Matrix (Fin (d + n)) (Fin (d + n)) K)
    (Xm : Matrix (Fin (d + n)) (Fin d) K) (Lm : Matrix (Fin d) (Fin (d + n)) K)
    (Y : Matrix (Fin (d + n)) (Fin n) K) (Z : Matrix (Fin n) (Fin (d + n)) K)
    (h1 : Lm * Xm = 1) (h2 : Lm * (A - 1) * Xm = 0) (hY : Lm * Y = 0) (hZ : Z * Y = 1)
    (hZX : Z * Xm = 0) (hYZ : Y * Z + Xm * Lm = 1) (μ : K) :
    (Z * A * Y - (Z * A * Xm) * (Lm * A * Y) - μ • (1 : Matrix (Fin n) (Fin n) K)).rank + d =
      (A - μ • (1 : Matrix (Fin (d + n)) (Fin (d + n)) K) + μ • (Xm * Lm)).rank := by
  set F : Matrix (Fin (d + n)) (Fin (d + n)) K := A - μ • 1 + μ • (Xm * Lm) with hF
  let Q : Matrix (Fin (d + n)) (Fin n ⊕ Fin d) K := fromCols Y Xm
  let Qi : Matrix (Fin n ⊕ Fin d) (Fin (d + n)) K := fromRows Z Lm
  have hQQi : Q * Qi = 1 := by
    simp only [Q, Qi, fromCols_mul_fromRows]; exact hYZ
  have hAX : Lm * A * Xm = 1 := by
    have : Lm * (A - 1) * Xm = Lm * A * Xm - Lm * Xm := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
    rw [this, h1] at h2
    exact sub_eq_zero.mp h2
  have hP : ∀ {p q : Type} (U : Matrix p (Fin (d + n)) K) (V : Matrix (Fin (d + n)) q K),
      U * F * V = U * A * V - μ • (U * V) + μ • (U * Xm * (Lm * V)) := by
    intro p q U V
    simp only [hF, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_one, Matrix.mul_assoc]
  have hblock : Qi * F * Q = fromBlocks (Z * A * Y - μ • 1) (Z * A * Xm) (Lm * A * Y) 1 := by
    have e : Qi * F * Q = fromBlocks (Z * F * Y) (Z * F * Xm) (Lm * F * Y) (Lm * F * Xm) := by
      simp only [Q, Qi]
      rw [Matrix.mul_assoc, mul_fromCols, fromRows_mul_fromCols]
      simp only [Matrix.mul_assoc]
    rw [e, hP Z Y, hP Z Xm, hP Lm Y, hP Lm Xm]
    simp [hZ, hZX, hY, h1, hAX]
  have hrank : F.rank = (Qi * F * Q).rank := by
    apply le_antisymm
    · calc F.rank = (Q * (Qi * F * Q) * Qi).rank := by
            congr 1
            calc F = (Q * Qi) * F * (Q * Qi) := by rw [hQQi]; simp
              _ = Q * (Qi * F * Q) * Qi := by simp only [Matrix.mul_assoc]
        _ ≤ _ := le_trans (Matrix.rank_mul_le_left _ _) (Matrix.rank_mul_le_right _ _)
    · exact le_trans (Matrix.rank_mul_le_left _ _) (Matrix.rank_mul_le_right _ _)
  rw [hrank, hblock, rank_fromBlocks_one]
  simp only [Fintype.card_fin]
  congr 2
  abel

end CFSG.LeanEval.Ore.GLCore
