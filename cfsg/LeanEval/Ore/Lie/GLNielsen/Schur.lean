module

public import LeanEval.Ore.Lie.GLCore.BlockPoly
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly

/-!
# Nielsen N2: Schur assembly and cyclicity of block-triangular matrices
-/

public section

namespace CFSG.LeanEval.Ore.GLNielsen

open Matrix Polynomial CFSG.LeanEval.Ore.GLCore

variable {K : Type*} [Field K] {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- Schur assembly: `[[A,B],[C,D]] = [[A₁,0],[C A₂⁻¹,S₁]] · [[A₂, A₁⁻¹B],[0,S₂]]`. -/
theorem schur_factor (A₁ A₂ : Matrix m m K) (B : Matrix m n K) (C : Matrix n m K) (D S₁ S₂ : Matrix n n K)
    (h1 : IsUnit A₁.det) (h2 : IsUnit A₂.det) (hS : D - C * (A₁ * A₂)⁻¹ * B = S₁ * S₂) :
    fromBlocks (A₁ * A₂) B C D =
      fromBlocks A₁ 0 (C * A₂⁻¹) S₁ * fromBlocks A₂ (A₁⁻¹ * B) 0 S₂ := by
  have e1 : A₁ * A₁⁻¹ = 1 := Matrix.mul_nonsing_inv _ h1
  have e2 : A₂⁻¹ * A₂ = 1 := Matrix.nonsing_inv_mul _ h2
  rw [fromBlocks_multiply]
  simp only [Matrix.mul_zero, add_zero, zero_add, Matrix.zero_mul]
  congr 1
  · rw [← Matrix.mul_assoc, e1, Matrix.one_mul]
  · rw [Matrix.mul_assoc, e2, Matrix.mul_one]
  · rw [← hS, Matrix.mul_inv_rev]
    simp only [Matrix.mul_assoc]
    abel

theorem minpoly_blockTri_lower {f₁ f₂ : K[X]} (hcop : IsCoprime f₁ f₂) (A : Matrix m m K)
    (S : Matrix n n K) (X : Matrix n m K) (hA : IsCyc A f₁) (hS : IsCyc S f₂) :
    IsCyc (fromBlocks A 0 X S) (f₁ * f₂) := by
  have hc : (fromBlocks A 0 X S).charpoly = f₁ * f₂ := by
    rw [Matrix.charpoly_fromBlocks_zero₁₂, hA.1, hS.1]
  refine ⟨hc, ?_⟩
  set M := fromBlocks A 0 X S
  have h0 : aeval M (minpoly K M) = 0 := minpoly.aeval K M
  rw [show M = fromBlocks A 0 X S from rfl, aeval_fromBlocks_lower, ← fromBlocks_zero] at h0
  obtain ⟨hA0, -, -, hS0⟩ := fromBlocks_inj.1 h0
  have d1 : f₁ ∣ minpoly K M := hA.2 ▸ minpoly.dvd K A hA0
  have d2 : f₂ ∣ minpoly K M := hS.2 ▸ minpoly.dvd K S hS0
  have d3 : f₁ * f₂ ∣ minpoly K M := hcop.mul_dvd d1 d2
  have d4 : minpoly K M ∣ f₁ * f₂ := hc ▸ Matrix.minpoly_dvd_charpoly M
  have hm1 : f₁.Monic := hA.1 ▸ Matrix.charpoly_monic A
  have hm2 : f₂.Monic := hS.1 ▸ Matrix.charpoly_monic S
  exact (eq_of_monic_of_associated (minpoly.monic (Matrix.isIntegral M)) (hm1.mul hm2)
    (associated_of_dvd_dvd d4 d3))

theorem minpoly_blockTri_upper {f₁ f₂ : K[X]} (hcop : IsCoprime f₁ f₂) (A : Matrix m m K)
    (S : Matrix n n K) (R : Matrix m n K) (hA : IsCyc A f₁) (hS : IsCyc S f₂) :
    IsCyc (fromBlocks A R 0 S) (f₁ * f₂) := by
  have hc : (fromBlocks A R 0 S).charpoly = f₁ * f₂ := by
    rw [Matrix.charpoly_fromBlocks_zero₂₁, hA.1, hS.1]
  refine ⟨hc, ?_⟩
  set M := fromBlocks A R 0 S
  have h0 : aeval M (minpoly K M) = 0 := minpoly.aeval K M
  rw [show M = fromBlocks A R 0 S from rfl, aeval_fromBlocks_upper, ← fromBlocks_zero] at h0
  obtain ⟨hA0, -, -, hS0⟩ := fromBlocks_inj.1 h0
  have d1 : f₁ ∣ minpoly K M := hA.2 ▸ minpoly.dvd K A hA0
  have d2 : f₂ ∣ minpoly K M := hS.2 ▸ minpoly.dvd K S hS0
  have d3 : f₁ * f₂ ∣ minpoly K M := hcop.mul_dvd d1 d2
  have d4 : minpoly K M ∣ f₁ * f₂ := hc ▸ Matrix.minpoly_dvd_charpoly M
  have hm1 : f₁.Monic := hA.1 ▸ Matrix.charpoly_monic A
  have hm2 : f₂.Monic := hS.1 ▸ Matrix.charpoly_monic S
  exact (eq_of_monic_of_associated (minpoly.monic (Matrix.isIntegral M)) (hm1.mul hm2)
    (associated_of_dvd_dvd d4 d3))

end CFSG.LeanEval.Ore.GLNielsen
