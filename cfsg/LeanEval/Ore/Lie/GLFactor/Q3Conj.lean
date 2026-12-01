module

public import LeanEval.Ore.Lie.GLCore.ExcConj
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Conjugating reflections: `-1 + a·φ` with `φ(a) = k ≠ 0`
-/

public section

namespace CFSG.LeanEval.Ore

open Module Matrix GLCore

variable {K : Type} [Field K] {ι : Type} [Fintype ι] [DecidableEq ι]

theorem exists_conj_refl (a φ a0 φ0 : ι → K) (hφ : φ ≠ 0) (hφ0 : φ0 ≠ 0)
    (hk : φ ⬝ᵥ a ≠ 0) (h : φ ⬝ᵥ a = φ0 ⬝ᵥ a0) :
    ∃ H Hi : Matrix ι ι K, H * Hi = 1 ∧ Hi * H = 1 ∧ H *ᵥ a = a0 ∧ φ0 ᵥ* H = φ := by
  obtain ⟨k, hkdef'⟩ : ∃ k, k = φ ⬝ᵥ a := ⟨_, rfl⟩
  have hkdef : φ ⬝ᵥ a = k := hkdef'.symm
  rw [hkdef] at hk h
  have hfin : Module.finrank K (LinearMap.ker (dotL φ)) =
      Module.finrank K (LinearMap.ker (dotL φ0)) := by
    have e1 := finrank_ker_dotL_add_one φ hφ
    have e2 := finrank_ker_dotL_add_one φ0 hφ0
    omega
  obtain ⟨Q⟩ : Nonempty (LinearMap.ker (dotL φ) ≃ₗ[K] LinearMap.ker (dotL φ0)) :=
    ⟨LinearEquiv.ofFinrankEq _ _ hfin⟩
  let proj : (ι → K) →ₗ[K] LinearMap.ker (dotL φ) :=
    LinearMap.codRestrict (LinearMap.ker (dotL φ))
      (LinearMap.id - (dotL φ).smulRight (k⁻¹ • a)) (fun y => by
        simp [dotProduct_sub, dotProduct_smul, hkdef, hk])
  let Pl : (ι → K) →ₗ[K] (ι → K) :=
    (dotL φ).smulRight (k⁻¹ • a0) + (LinearMap.ker (dotL φ0)).subtype ∘ₗ Q.toLinearMap ∘ₗ proj
  have hproj : ∀ y, ((proj y : LinearMap.ker (dotL φ)) : ι → K) = y - (φ ⬝ᵥ y) • (k⁻¹ • a) := fun y => rfl
  have hdot : ∀ y, φ0 ⬝ᵥ Pl y = φ ⬝ᵥ y := by
    intro y
    have hmem : ((Q (proj y) : LinearMap.ker (dotL φ0)) : ι → K) ∈ LinearMap.ker (dotL φ0) :=
      (Q (proj y)).2
    have : φ0 ⬝ᵥ ((Q (proj y) : LinearMap.ker (dotL φ0)) : ι → K) = 0 := hmem
    simp only [Pl, LinearMap.add_apply, LinearMap.smulRight_apply, dotL_apply, LinearMap.coe_comp,
      Function.comp_apply, Submodule.subtype_apply, LinearEquiv.coe_coe, dotProduct_add, dotProduct_smul,
      smul_eq_mul, this, add_zero]
    rw [← h]
    field_simp
  have hinj : Function.Injective Pl := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro y hy
    have h1 : φ ⬝ᵥ y = 0 := by rw [← hdot, hy, dotProduct_zero]
    have h2 : proj y = ⟨y, h1⟩ := by
      apply Subtype.ext
      rw [hproj]; simp [h1]
    have h3 : ((Q (proj y) : LinearMap.ker (dotL φ0)) : ι → K) = 0 := by
      have : Pl y = (dotL φ y) • (k⁻¹ • a0) + ((Q (proj y) : LinearMap.ker (dotL φ0)) : ι → K) := rfl
      rw [hy] at this
      simpa [h1] using this.symm
    have h4 : proj y = 0 := by
      apply Q.injective
      apply Subtype.ext
      simpa using h3
    rw [h2] at h4
    exact congrArg Subtype.val h4
  let Pe : (ι → K) ≃ₗ[K] (ι → K) := LinearEquiv.ofInjectiveEndo Pl hinj
  have hPe : ∀ y, Pe y = Pl y := fun y => rfl
  refine ⟨LinearMap.toMatrix' (Pe : (ι → K) →ₗ[K] (ι → K)),
    LinearMap.toMatrix' (Pe.symm : (ι → K) →ₗ[K] (ι → K)), ?_, ?_, ?_, ?_⟩
  · rw [← LinearMap.toMatrix'_comp]
    have : (Pe : (ι → K) →ₗ[K] (ι → K)) ∘ₗ (Pe.symm : (ι → K) →ₗ[K] (ι → K)) = LinearMap.id := by
      ext v; simp
    rw [this, LinearMap.toMatrix'_id]
  · rw [← LinearMap.toMatrix'_comp]
    have : (Pe.symm : (ι → K) →ₗ[K] (ι → K)) ∘ₗ (Pe : (ι → K) →ₗ[K] (ι → K)) = LinearMap.id := by
      ext v; simp
    rw [this, LinearMap.toMatrix'_id]
  · rw [LinearMap.toMatrix'_mulVec, LinearEquiv.coe_coe, hPe]
    have hpa : proj a = 0 := by
      apply Subtype.ext; rw [hproj]; simp [hkdef, hk]
    have : Pl a = (dotL φ a) • (k⁻¹ • a0) + ((Q (proj a) : LinearMap.ker (dotL φ0)) : ι → K) := rfl
    rw [this, hpa]
    simp [hkdef, hk, smul_smul]
  · funext j
    calc (φ0 ᵥ* LinearMap.toMatrix' (Pe : (ι → K) →ₗ[K] (ι → K))) j
        = (φ0 ᵥ* LinearMap.toMatrix' (Pe : (ι → K) →ₗ[K] (ι → K))) ⬝ᵥ Pi.single j 1 := by simp
      _ = φ0 ⬝ᵥ (LinearMap.toMatrix' (Pe : (ι → K) →ₗ[K] (ι → K)) *ᵥ Pi.single j 1) :=
          (Matrix.dotProduct_mulVec _ _ _).symm
      _ = φ0 ⬝ᵥ Pl (Pi.single j 1) := by rw [LinearMap.toMatrix'_mulVec]; rfl
      _ = φ ⬝ᵥ Pi.single j 1 := hdot _
      _ = φ j := by simp

end CFSG.LeanEval.Ore
