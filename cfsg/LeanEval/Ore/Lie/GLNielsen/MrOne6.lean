module

public import LeanEval.Ore.Lie.GLNielsen.MrOne5
public import LeanEval.Ore.Lie.GLNielsen.Schur

/-!
# N5 `mr_one`, part 6: block data `B₁ = Q ⊕ R`, `Y₁ = cQ⁻¹ ⊕ cR⁻¹` and the coprime case
-/

public section

namespace CFSG.LeanEval.Ore.GLNielsen

open Polynomial Matrix CFSG.LeanEval.Ore.GLCore

variable {K : Type*} [Field K] {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

theorem block_data [Nonempty m] [Nonempty n] {Q : Matrix m m K} {R : Matrix n n K} {f₁ f₂ : K[X]}
    {c : K} (hc : c ≠ 0) (hQc : IsCyc Q f₁) (hRc : IsCyc R f₂) (hQ0 : f₁.coeff 0 ≠ 0)
    (hR0 : f₂.coeff 0 ≠ 0) (hcop : IsCoprime f₁ f₂) :
    ∃ p₁ p₂ : K[X], IsCoprime p₁ p₂ ∧ IsCyc (fromBlocks Q 0 0 R) (f₁ * f₂) ∧
      IsCyc (fromBlocks (c • Q⁻¹) 0 0 (c • R⁻¹)) (p₁ * p₂) ∧
      fromBlocks Q 0 0 R * fromBlocks (c • Q⁻¹) 0 0 (c • R⁻¹) = c • 1 ∧
      ∀ (i0 : m) (j0 : n), ∃ E1 : Matrix (m ⊕ n) (m ⊕ n) K, IsCyc E1 (p₁ * p₂) ∧
        fromBlocks Q 0 0 R * E1 =
          c • 1 + vecMulVec (c • (Pi.single (Sum.inl i0) 1 : m ⊕ n → K)) (Pi.single (Sum.inr j0) 1) := by
  classical
  have hQu : IsUnit Q.det := isUnit_det_of_isCyc' hQc hQ0
  have hRu : IsUnit R.det := isUnit_det_of_isCyc' hRc hR0
  have hY1 : IsCyc (c • Q⁻¹) (c • Q⁻¹).charpoly := isCyc_smul_inv hQc hQu hc
  have hY2 : IsCyc (c • R⁻¹) (c • R⁻¹).charpoly := isCyc_smul_inv hRc hRu hc
  have e1 : (c • Q⁻¹) * Q = c • 1 := by
    rw [Matrix.smul_mul, Matrix.nonsing_inv_mul _ hQu]
  have e2 : (c • R⁻¹) * R = c • 1 := by
    rw [Matrix.smul_mul, Matrix.nonsing_inv_mul _ hRu]
  have hcop' : IsCoprime (c • Q⁻¹).charpoly (c • R⁻¹).charpoly :=
    coprime_charpoly_of_inv hc e1 e2 (by rw [hQc.1, hRc.1]; exact hcop)
  refine ⟨_, _, hcop', minpoly_blockTri_upper hcop Q R 0 hQc hRc,
    minpoly_blockTri_upper hcop' _ _ 0 hY1 hY2, ?_, fun i0 j0 => ?_⟩
  · rw [fromBlocks_multiply]
    simp only [Matrix.mul_zero, add_zero, Matrix.zero_mul, zero_add]
    rw [Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_nonsing_inv _ hQu, Matrix.mul_nonsing_inv _ hRu]
    rw [← Matrix.fromBlocks_one, Matrix.fromBlocks_smul]
    simp
  · set N' : Matrix m n K := Matrix.of fun i j => if i = i0 ∧ j = j0 then (1 : K) else 0 with hN'
    have f1 : Q * (c • Q⁻¹) = c • 1 := by rw [Matrix.mul_smul, Matrix.mul_nonsing_inv _ hQu]
    have f2 : R * (c • R⁻¹) = c • 1 := by rw [Matrix.mul_smul, Matrix.mul_nonsing_inv _ hRu]
    refine ⟨fromBlocks (c • Q⁻¹) ((c • Q⁻¹) * N') 0 (c • R⁻¹),
      minpoly_blockTri_upper hcop' _ _ _ hY1 hY2, ?_⟩
    rw [fromBlocks_multiply]
    simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
    rw [f1, f2, ← Matrix.mul_assoc, f1, Matrix.smul_mul, Matrix.one_mul]
    ext (i | i) (j | j)
    · by_cases h : i = j <;> simp [h, Matrix.one_apply, vecMulVec_apply, Pi.single_apply]
    · by_cases h1 : i = i0 <;> by_cases h2 : j = j0 <;> simp [hN', vecMulVec_apply, Pi.single_apply, h1, h2]
    · simp [vecMulVec_apply, Pi.single_apply]
    · by_cases h : i = j <;> simp [h, Matrix.one_apply, vecMulVec_apply, Pi.single_apply]

end CFSG.LeanEval.Ore.GLNielsen
