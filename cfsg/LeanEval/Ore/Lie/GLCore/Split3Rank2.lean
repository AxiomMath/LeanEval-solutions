module

public import LeanEval.Ore.Lie.GLCore.Split3Rank

/-!
# Kernel of `A - ε + εP`, dimension of `G_ε` (paper proof §1.3, §1.4)
-/

public section

namespace CFSG.LeanEval.Ore.GLCore

open Module

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]

theorem Pm_apply (x : Fin 2 → V) (ℓ : Fin 2 → Module.Dual K V) (v : V) :
    Pm x ℓ v = ∑ i, ℓ i v • x i := by
  simp [Pm, LinearMap.sum_apply, LinearMap.smulRight_apply]

theorem Pm_mem (x : Fin 2 → V) (ℓ : Fin 2 → Module.Dual K V) (v : V) : Pm x ℓ v ∈ (Wsp x : Submodule K V) := by
  rw [Pm_apply]
  exact Submodule.sum_mem _ fun i _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

theorem ell_Pm (x : Fin 2 → V) (ℓ : Fin 2 → Module.Dual K V)
    (hb1 : ∀ i j, ℓ i (x j) = if i = j then 1 else 0) (i : Fin 2) (v : V) :
    ℓ i (Pm x ℓ v) = ℓ i v := by
  rw [Pm_apply, map_sum]
  simp only [map_smul, hb1, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]
  simp

/-- `ker (A - ε + εP)` injects into `V' ⊓ G_ε`. -/
theorem finrank_ker_le [FiniteDimensional K V] (A : V ≃ₗ[K] V) (ε : K) (x : Fin 2 → V)
    (ℓ : Fin 2 → Module.Dual K V) (hb1 : ∀ i j, ℓ i (x j) = if i = j then 1 else 0) :
    finrank K (LinearMap.ker (shf (A : V →ₗ[K] V) ε + ε • Pm x ℓ)) ≤
      finrank K ↥(Vp ℓ ⊓ Gsp (A : V →ₗ[K] V) ε x) := by
  set F := shf (A : V →ₗ[K] V) ε + ε • Pm x ℓ with hF
  let φ : LinearMap.ker F →ₗ[K] V := (LinearMap.id - Pm x ℓ) ∘ₗ (LinearMap.ker F).subtype
  have hφ : ∀ v : LinearMap.ker F, φ v = (v : V) - Pm x ℓ v := fun v => rfl
  have hker : ∀ v : LinearMap.ker F, shf (A : V →ₗ[K] V) ε v + ε • Pm x ℓ v = 0 := fun v => v.2
  have hmem : ∀ v : LinearMap.ker F, φ v ∈ Vp ℓ ⊓ Gsp (A : V →ₗ[K] V) ε x := by
    intro v
    rw [Submodule.mem_inf]
    refine ⟨?_, ?_⟩
    · rw [Vp, Submodule.mem_iInf]
      intro i
      rw [LinearMap.mem_ker, hφ, map_sub, ell_Pm x ℓ hb1, sub_self]
    · show shf (A : V →ₗ[K] V) ε (φ v) ∈ ((Wsp x : Submodule K V)).map (A : V →ₗ[K] V)
      refine ⟨-(Pm x ℓ v), Submodule.neg_mem _ (Pm_mem x ℓ v), ?_⟩
      have h1 := hker v
      rw [hφ, map_sub]
      simp only [shf, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply] at h1 ⊢
      simp only [map_neg, LinearEquiv.coe_coe]
      have h2 : (A : V →ₗ[K] V) v - ε • (v : V) = -(ε • Pm x ℓ v) := eq_neg_of_add_eq_zero_left h1
      rw [LinearEquiv.coe_coe] at h2
      rw [h2]
      abel
  let ψ := φ.codRestrict (Vp ℓ ⊓ Gsp (A : V →ₗ[K] V) ε x) hmem
  have hinj : Function.Injective ψ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    have h0 : φ v = 0 := by
      have := congrArg Subtype.val hv
      simpa [ψ] using this
    have hv' : (v : V) = Pm x ℓ v := by
      rw [hφ] at h0
      exact sub_eq_zero.mp h0
    have h1 := hker v
    rw [← hv'] at h1
    simp only [shf, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply] at h1
    have h3 : A (v : V) = 0 := by
      have : (A : V →ₗ[K] V) v - ε • (v : V) + ε • (v : V) = 0 := h1
      simpa using this
    have h4 : (v : V) = 0 := by simpa using h3
    exact Subtype.ext h4
  exact LinearMap.finrank_le_finrank_of_injective hinj

end CFSG.LeanEval.Ore.GLCore
