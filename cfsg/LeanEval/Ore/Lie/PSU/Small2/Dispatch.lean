module

public import LeanEval.Ore.Lie.PSU.Small2.DataStubs
public import LeanEval.Ore.Lie.PSU.Small2.SmallDispatch

/-!
# Small-`q` PSU: `leviFactorEven'_small`, `leviFactorOdd'_small` from the data statements
-/

public section

namespace CFSG.LeanEval.Ore.SUn.Cell

open Polynomial Matrix CFSG.LeanEval.Ore.GLCore CFSG.LeanEval.Ore.SUn.Small2 CFSG.LeanEval.Ore.SU3
  CFSG.LeanEval.Ore.GLNielsen

variable {K : Type} [Field K] [Finite K] {σ : K →+* K} {m : ℕ}

theorem glData_all {q : ℕ} (hσq : ∀ x, σ x = x ^ q) (hσ : ∀ x, σ (σ x) = x)
    (hK : Nat.card K = q ^ 2) (hq : 2 ≤ q) (hm : 2 ≤ m) (l : GL (Fin m) K)
    (hdet : (l : Matrix (Fin m) (Fin m) K).det = σ (l : Matrix (Fin m) (Fin m) K).det)
    (hnc : ∀ a : K, (l : Matrix (Fin m) (Fin m) K) ≠ a • 1) :
    GLData σ m (l : Matrix (Fin m) (Fin m) K) := by
  by_cases h4 : 4 ≤ m
  · have hδ0 : (l : Matrix (Fin m) (Fin m) K).det ≠ 0 := by
      have := (Matrix.isUnit_iff_isUnit_det (l : Matrix (Fin m) (Fin m) K)).1 l.isUnit
      exact this.ne_zero
    obtain ⟨f₁, f₂, g₁, g₂, hf₁, hf₂, hg₁, hg₂, hfd, hgd, hd₁, hd₂, hcf, hcg, hf0, hg0, hδ, hshape⟩ :=
      exists_famPoly hσq hσ hK hq h4 hdet.symm hδ0
    have hK4 : 4 ≤ Nat.card K := by
      rw [hK]; calc 4 = 2 ^ 2 := by norm_num
        _ ≤ q ^ 2 := Nat.pow_le_pow_left hq 2
    obtain ⟨B, E, hBE, hB, hE⟩ := nielsen_two hK4 (by simpa using h4) hf₁ hf₂ hg₁ hg₂
      (by simpa using hfd) (by simpa using hgd) hd₁ hd₂ hcf hcg hf0 hg0 hnc hδ.symm
    have hBu : IsUnit B.det := isUnit_det_of_isCyc hB hf0
    have hinv : B⁻¹ * (l : Matrix (Fin m) (Fin m) K) = E := by
      rw [hBE, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hBu, Matrix.one_mul]
    have hE' : IsCyc (B⁻¹ * (l : Matrix (Fin m) (Fin m) K)) (g₁ * g₂) := by rw [hinv]; exact hE
    rcases hshape with ⟨hg, hU, hfix, p, r, hpr, hcop, hp, hdf⟩ | ⟨α, h, hfh, hev, hgh, hUf, hUg, hfx⟩
    · refine Or.inl (Or.inl ⟨B, f₁ * f₂, hBu, hB, ?_, hU, hfix, detFix_of_split hB hpr hcop hp hdf⟩)
      rw [← hg]; exact hE'
    · refine Or.inl (Or.inr ⟨B, α, h, hBu, ?_, hev, ?_, ?_, ?_, ?_⟩)
      · rw [← hfh]; exact hB
      · rw [← hgh]; exact hE'
      · rw [← hfh]; exact hUf
      · rw [← hgh]; exact hUg
      · rw [← hfh]; exact hfx
  · exact glData_small hσq hσ hK hq (by omega) l hdet hnc

theorem leviFactorEven'_small' {q : ℕ} (hσq : ∀ x, σ x = x ^ q) (hσ : ∀ x, σ (σ x) = x)
    (hK : Nat.card K = q ^ 2) (hq : 2 ≤ q) (hm : 2 ≤ m) :
    LeviFactorEven' q σ m := fun l hdet hnc =>
  leviFactorEven_of_glData hσq hσ hK hq hm l (glData_all hσq hσ hK hq hm l hdet hnc)

theorem leviFactorOdd'_small' {q : ℕ} (hσq : ∀ x, σ x = x ^ q) (hσ : ∀ x, σ (σ x) = x)
    (hK : Nat.card K = q ^ 2) (hq : 2 ≤ q) (hm : 2 ≤ m) :
    LeviFactorOdd' q σ m := fun l hdet hnc =>
  leviFactorOdd_of_glData hσq hσ hK hq hm l (glData_all hσq hσ hK hq hm l hdet hnc)

end CFSG.LeanEval.Ore.SUn.Cell
