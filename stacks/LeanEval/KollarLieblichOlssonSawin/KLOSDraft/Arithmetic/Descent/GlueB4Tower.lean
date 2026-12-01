module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.GlueB4Alg

set_option maxSynthPendingDepth 3

/-!
# G3-glue-B4: enlarging the base field of a spread-out algebra (`Rr' = k₂ ⊗_{k₁} Rr`)
-/

@[expose] public noncomputable section

open TensorProduct

universe u

namespace KLOS.Descent.Glue

/-- the tower equivalence `K ⊗_{k₂} (k₂ ⊗_{k₁} Rr) ≃ R`. -/
def towerEquiv {k₁ k₂ K R Rr : Type u} [Field k₁] [Field k₂] [Field K]
    [Algebra k₁ k₂] [Algebra k₂ K] [Algebra k₁ K] [IsScalarTower k₁ k₂ K]
    [CommRing R] [Algebra K R] [CommRing Rr] [Algebra k₁ Rr] (e : K ⊗[k₁] Rr ≃ₐ[K] R) :
    K ⊗[k₂] (k₂ ⊗[k₁] Rr) ≃ₐ[K] R :=
  (Algebra.TensorProduct.cancelBaseChange k₁ k₂ K K Rr).trans e

theorem towerEquiv_apply {k₁ k₂ K R Rr : Type u} [Field k₁] [Field k₂] [Field K]
    [Algebra k₁ k₂] [Algebra k₂ K] [Algebra k₁ K] [IsScalarTower k₁ k₂ K]
    [CommRing R] [Algebra K R] [CommRing Rr] [Algebra k₁ Rr] (e : K ⊗[k₁] Rr ≃ₐ[K] R) (r : Rr) :
    towerEquiv (k₂ := k₂) e (1 ⊗ₜ[k₂] (1 ⊗ₜ[k₁] r)) = e (1 ⊗ₜ[k₁] r) := by
  simp [towerEquiv]

/-- Rational points of `Rr` give rational points of `k₂ ⊗ Rr`. -/
theorem tower_pts {k₁ k₂ K R Rr : Type u} [Field k₁] [Field k₂] [Field K]
    [Algebra k₁ k₂] [Algebra k₂ K] [Algebra k₁ K] [IsScalarTower k₁ k₂ K]
    [CommRing R] [Algebra K R] [CommRing Rr] [Algebra k₁ Rr] (e : K ⊗[k₁] Rr ≃ₐ[K] R)
    (w : R →ₐ[K] K) (w₀ : Rr →ₐ[k₁] k₁)
    (hw : ∀ r, w (e (1 ⊗ₜ[k₁] r)) = algebraMap k₁ K (w₀ r)) :
    ∃ w₀' : (k₂ ⊗[k₁] Rr) →ₐ[k₂] k₂,
      ∀ r, w (towerEquiv (k₂ := k₂) e (1 ⊗ₜ[k₂] r)) = algebraMap k₂ K (w₀' r) := by
  classical
  let φ0 : Rr →ₐ[k₁] k₂ := (Algebra.ofId k₁ k₂).comp w₀
  let w₀' : (k₂ ⊗[k₁] Rr) →ₐ[k₂] k₂ := Algebra.TensorProduct.productLeftAlgHom (AlgHom.id k₂ k₂) φ0
  refine ⟨w₀', fun r => ?_⟩
  induction r using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [TensorProduct.tmul_add, map_add, map_add, hx, hy, map_add, map_add]
  | tmul a r =>
    have h1 : (1 : K) ⊗ₜ[k₂] (a ⊗ₜ[k₁] r) = (algebraMap k₂ K a) ⊗ₜ[k₂] ((1 : k₂) ⊗ₜ[k₁] r) := by
      rw [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul, TensorProduct.smul_tmul',
        smul_eq_mul, mul_one]
    rw [h1]
    have h2 : (algebraMap k₂ K a) ⊗ₜ[k₂] ((1 : k₂) ⊗ₜ[k₁] r) =
        (algebraMap k₂ K a) • ((1 : K) ⊗ₜ[k₂] ((1 : k₂) ⊗ₜ[k₁] r)) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [h2, map_smul, map_smul, smul_eq_mul, towerEquiv_apply, hw]
    have h3 : w₀' (a ⊗ₜ[k₁] r) = a * algebraMap k₁ k₂ (w₀ r) := by
      simp [w₀', φ0, Algebra.TensorProduct.productLeftAlgHom]
    rw [h3, map_mul, ← IsScalarTower.algebraMap_apply k₁ k₂ K]

/-- Enlarging the base field of a spread-out algebra: `Rr' = k₂ ⊗_{k₁} Rr` is a smooth
geometrically integral domain over `k₂`. -/
theorem spread_tower {k₁ k₂ K R Rr : Type u} [Field k₁] [Field k₂] [Field K] [IsAlgClosed K]
    [Algebra k₁ k₂] [Algebra k₂ K] [Algebra k₁ K] [IsScalarTower k₁ k₂ K]
    [CommRing R] [Algebra K R] [IsDomain R] [CommRing Rr] [Algebra k₁ Rr]
    [Algebra.Smooth k₁ Rr] (e : K ⊗[k₁] Rr ≃ₐ[K] R) :
    IsDomain (k₂ ⊗[k₁] Rr) ∧ Algebra.Smooth k₂ (k₂ ⊗[k₁] Rr) ∧
      Algebra.IsGeometricallyIntegral k₂ (k₂ ⊗[k₁] Rr) := by
  classical
  refine ⟨?_, inferInstance, ?_⟩
  · haveI := B4.flat_of_field k₂ (k₂ ⊗[k₁] Rr)
    have hinj : Function.Injective
        (Algebra.TensorProduct.includeRight : (k₂ ⊗[k₁] Rr) →ₐ[k₂] K ⊗[k₂] (k₂ ⊗[k₁] Rr)) :=
      Algebra.TensorProduct.includeRight_injective (algebraMap k₂ K).injective
    exact Function.Injective.isDomain
      ((towerEquiv (k₂ := k₂) e).toRingEquiv.toRingHom.comp
        (Algebra.TensorProduct.includeRight :
          (k₂ ⊗[k₁] Rr) →ₐ[k₂] K ⊗[k₂] (k₂ ⊗[k₁] Rr)).toRingHom)
      ((towerEquiv (k₂ := k₂) e).injective.comp hinj)
  · refine (Algebra.isGeometricallyIntegral_iff_isDomain_tensorProduct _ _).2 ?_
    intro k' _ _
    exact B4.isDomain_tensor_of_equiv (towerEquiv (k₂ := k₂) e) k'

end KLOS.Descent.Glue

end
