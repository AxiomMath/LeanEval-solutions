module

public import LeanEval.Ore.Lie.PSp.SiegelRepair.CTr.Fin3K
public import LeanEval.Ore.Lie.PSp.SiegelRepair.CTr.LevConj
public import LeanEval.Ore.Lie.PSp.SiegelRepair.CTr.NFfix
public import LeanEval.Ore.Lie.PSp.SiegelRepair.CTr.Rng
public import LeanEval.Ore.Lie.PSp.SiegelRepair.Move

/-!
# `CTrans` for `n = 3`: normalization to `u = e₀, v = e₁` and the finite table
-/

public section

namespace CFSG.LeanEval.Ore

open CFSG.Open Matrix PSpTorus

variable {K : Type} [Field K]

theorem ctrans_three [Finite K] (g : GL (Fin 3 ⊕ Fin 3) K) (hg : g ∈ StatedSp 3 K)
    (hex : Nat.card K = 2 ∨ Nat.card K = 3)
    (C B : Matrix (Fin 3) (Fin 3) K) (A : GL (Fin 3) K) (hD : SiegelData0 g C B A)
    (u v : Fin 3 → K) (hu : u ≠ 0) (hv : v ≠ 0)
    (hr : vecMulVec u v = (A : Matrix (Fin 3) (Fin 3) K) - 1)
    (hvv : ¬ ∃ γ : K, C = γ • vecMulVec v v) : SiegelCell 3 K g := by
  have hdet : (A : Matrix (Fin 3) (Fin 3) K).det = 1 := hD.2.2.1
  have hA : (A : Matrix (Fin 3) (Fin 3) K) = (1 : K) • 1 + vecMulVec u v := by
    rw [one_smul, hr]; abel
  have hvu : v ⬝ᵥ u = 0 := by
    have := det_one_add_vecMulVec' u v
    rw [one_smul] at hA
    rw [← hA, hdet] at this
    linear_combination -this
  obtain ⟨R, hR, hRe, hvR⟩ := nf_fixed (a := (0 : Fin 3)) (b := 1) (by decide) hu hv hvu
  have i1 : R⁻¹ * R = 1 := Matrix.nonsing_inv_mul _ hR
  have i2 : R * R⁻¹ = 1 := Matrix.mul_nonsing_inv _ hR
  obtain ⟨C', B', A', hD', hA', hC'⟩ := data0_levconj hg hD i1 i2
  have hAn : R⁻¹ * (A : Matrix (Fin 3) (Fin 3) K) * R = (1 : K) • 1 + vecMulVec (Pi.single 0 1) (Pi.single 1 1) :=
    conj_normal hR hA hRe hvR
  have hA'e : (A' : Matrix (Fin 3) (Fin 3) K) = 1 + Eu 0 1 := by
    rw [hA', hAn, one_smul, Eu_eq_vecMulVec]
  have hC's : C'ᵀ = C' := hD'.1
  have hne' : ¬ (C' 0 0 = 0 ∧ C' 0 1 = 0 ∧ C' 0 2 = 0 ∧ C' 1 2 = 0 ∧ C' 2 2 = 0) := by
    rintro ⟨h00, h01, h02, h12, h22⟩
    apply hvv
    obtain ⟨γ, hγ⟩ : ∃ γ, γ = C' 1 1 := ⟨_, rfl⟩
    refine ⟨γ, ?_⟩
    have h10 : C' 1 0 = 0 := by rw [← h01]; simpa using (congrFun₂ hC's 0 1)
    have h20 : C' 2 0 = 0 := by rw [← h02]; simpa using (congrFun₂ hC's 0 2)
    have h21 : C' 2 1 = 0 := by rw [← h12]; simpa using (congrFun₂ hC's 1 2)
    have hC'e : C' = γ • vecMulVec (Pi.single 1 1 : Fin 3 → K) (Pi.single 1 1) := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [vecMulVec_apply, Pi.single_apply, hγ, h00, h01, h02, h10, h12, h20, h21, h22]
    have hCe : R⁻¹ᵀ * C' * R⁻¹ = C := by
      have t : R⁻¹ᵀ * Rᵀ = 1 := by rw [← Matrix.transpose_mul, i2, Matrix.transpose_one]
      rw [hC']
      calc R⁻¹ᵀ * (Rᵀ * C * R) * R⁻¹ = (R⁻¹ᵀ * Rᵀ) * C * (R * R⁻¹) := by simp only [Matrix.mul_assoc]
        _ = C := by rw [t, i2]; simp
    have hv' : (Pi.single 1 1 : Fin 3 → K) ᵥ* R⁻¹ = v := by
      calc (Pi.single 1 1 : Fin 3 → K) ᵥ* R⁻¹ = (v ᵥ* R) ᵥ* R⁻¹ := by rw [hvR]
        _ = v ᵥ* (R * R⁻¹) := by rw [vecMul_vecMul]
        _ = v := by rw [i2, vecMul_one]
    have hv'' : R⁻¹ᵀ *ᵥ (Pi.single 1 1 : Fin 3 → K) = v := by
      rw [Matrix.mulVec_transpose, hv']
    rw [← hCe, hC'e, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_vecMulVec, vecMulVec_mul, hv'', hv']
  obtain ⟨B0, ε, hB0, hε, hdetP, hservP⟩ := fin3_K hex C' hC's hne'
  obtain ⟨-, -, -, k0, hform⟩ := hD'
  have hεε : ε * ε = 1 := by rcases hε with rfl | rfl <;> simp
  let A'' : GL (Fin 3) K := Matrix.GeneralLinearGroup.mkOfDetNeZero
    (ε • ((1 + B0 * C') * (1 + Eu 0 1))) (by rw [hdetP]; exact one_ne_zero)
  have hA'' : (A'' : Matrix (Fin 3) (Fin 3) K) = ε • ((1 + B0 * C') * (1 + Eu 0 1)) := rfl
  refine siegelCell_of_up g hg k0 C' B' A' hform B0 hB0 ε hε A'' (by rw [hA'']; exact hdetP)
    (by rw [hA'']; exact hservP) ?_
  rw [hA'', hA'e, smul_smul, hεε, one_smul]

end CFSG.LeanEval.Ore
