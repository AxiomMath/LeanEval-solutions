module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.GlueWEAlg
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.GlueB2
public import StacksFrontier.RingTheory.GeometricallyIntegral.Defs

set_option maxSynthPendingDepth 3

/-!
# Algebra for the descent `K̄ → K` in `relWeil_testRing`
-/

@[expose] public noncomputable section

open TensorProduct Polynomial

universe u


namespace KLOS.Descent.WE

variable {k : Type u} [Field k] {f : k[X]} (K : Type u) [Field K] [Algebra k K]

/-- `K ⊗_k k[X]` is a domain. -/
instance isDomain_tensor_poly : IsDomain (K ⊗[k] k[X]) :=
  (polyEquivTensor k K).toRingEquiv.symm.toMulEquiv.isDomain

/-- `K ⊗_k A'` is a domain, for any field extension `K/k` and `f ≠ 0`. -/
theorem isDomain_tensor_away (hf : f ≠ 0) : IsDomain (K ⊗[k] Localization.Away f) := by
  letI : Algebra (K ⊗[k] k[X]) (K ⊗[k] Localization.Away f) :=
    (Algebra.TensorProduct.map (AlgHom.id k K)
      (IsScalarTower.toAlgHom k k[X] (Localization.Away f))).toRingHom.toAlgebra
  haveI : IsScalarTower K (K ⊗[k] k[X]) (K ⊗[k] Localization.Away f) :=
    IsScalarTower.of_algebraMap_eq fun a => by
      simp [RingHom.algebraMap_toAlgebra, Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.map_tmul]
  have hloc : IsLocalization (Submonoid.map
      (Algebra.TensorProduct.includeRight : k[X] →ₐ[k] K ⊗[k] k[X]) (Submonoid.powers f))
      (K ⊗[k] Localization.Away f) := by
    refine IsLocalization.tensorProduct_tensorProduct_right k K (Submonoid.powers f)
      (Localization.Away f) ?_
    refine RingHom.ext fun x => ?_
    simp [RingHom.algebraMap_toAlgebra, Algebra.TensorProduct.map_tmul]
  have hinj : Function.Injective (Algebra.TensorProduct.includeRight : k[X] →ₐ[k] K ⊗[k] k[X]) :=
    Algebra.TensorProduct.includeRight_injective (RingHom.injective _)
  refine IsLocalization.isDomain_of_le_nonZeroDivisors (R := K ⊗[k] k[X]) (S := K ⊗[k] Localization.Away f)
    (M := Submonoid.map
      (Algebra.TensorProduct.includeRight : k[X] →ₐ[k] K ⊗[k] k[X]) (Submonoid.powers f)) ?_
  rintro _ ⟨y, ⟨n, rfl⟩, rfl⟩
  apply mem_nonZeroDivisors_of_ne_zero
  intro h
  have : f ^ n = 0 := hinj (by simpa using h)
  exact pow_ne_zero n hf this

section Equiv

variable (K' : Type u) [Field K'] [Algebra k K'] [Algebra K K'] [IsScalarTower k K K']
  (Rr : Type u) [CommRing Rr] [Algebra K Rr]

/-- the base change `K' ⊗_K Rr`. -/
abbrev RrBC : Type u := K' ⊗[K] Rr

/-- `(B ⊗_K Rr) ⊗_K K' ≃ (B ⊗_K K') ⊗_K Rr`. -/
def e1 : (testRing (f := f) K Rr) ⊗[K] K' ≃ₐ[K]
    ((K ⊗[k] Localization.Away f) ⊗[K] K') ⊗[K] Rr :=
  (Algebra.TensorProduct.assoc K K K (K ⊗[k] Localization.Away f) Rr K').trans
    ((Algebra.TensorProduct.congr (AlgEquiv.refl) (Algebra.TensorProduct.comm K Rr K')).trans
      (Algebra.TensorProduct.assoc K K K (K ⊗[k] Localization.Away f) K' Rr).symm)

/-- `(K ⊗_k A') ⊗_K K' ≃ K' ⊗_k A'`. -/
def e2 : ((K ⊗[k] Localization.Away f) ⊗[K] K') ≃ₐ[K] (K' ⊗[k] Localization.Away f) :=
  (Algebra.TensorProduct.comm K (K ⊗[k] Localization.Away f) K').trans
    ((Algebra.TensorProduct.cancelBaseChange k K K' K' (Localization.Away f)).restrictScalars K)

/-- `(K' ⊗_k A') ⊗_K Rr ≃ (K' ⊗_k A') ⊗_{K'} (K' ⊗_K Rr)`. -/
def e3 : ((K' ⊗[k] Localization.Away f) ⊗[K] Rr) ≃ₐ[K]
    testRing (f := f) K' (RrBC (K := K) K' Rr) :=
  ((Algebra.TensorProduct.cancelBaseChange K K' (K' ⊗[k] Localization.Away f)
    (K' ⊗[k] Localization.Away f) Rr).restrictScalars K).symm

/-- The comparison `S ⊗_K K' ≃ S'` where `S' = testRing K' (K' ⊗_K Rr)`. -/
def eS : (testRing (f := f) K Rr) ⊗[K] K' ≃ₐ[K] testRing (f := f) K' (RrBC (K := K) K' Rr) :=
  (e1 (f := f) K K' Rr).trans
    ((Algebra.TensorProduct.congr (e2 (f := f) K K') AlgEquiv.refl).trans (e3 (f := f) K K' Rr))

/-- The ring map `S → S'`. -/
def pS : testRing (f := f) K Rr →+* testRing (f := f) K' (RrBC (K := K) K' Rr) :=
  ((eS (f := f) K K' Rr).toAlgHom.toRingHom).comp
    (Algebra.TensorProduct.includeLeft : testRing (f := f) K Rr →ₐ[K] _ ⊗[K] K').toRingHom

theorem pS_psiS :
    (pS (f := f) K K' Rr).comp (psiS (f := f) K Rr) = psiS (f := f) K' (RrBC (K := K) K' Rr) := by
  refine RingHom.ext fun a => ?_
  simp only [pS, eS, e1, e2, e3, AlgHom.toRingHom_eq_coe, AlgEquiv.toAlgHom_toRingHom, AlgEquiv.toRingHom_trans, psiS, incA,
    RingHom.coe_comp, RingHom.coe_coe, AlgEquiv.coe_restrictScalars, Function.comp_apply,
    Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.algebraMap_apply,
    Algebra.algebraMap_self, RingHom.id_apply, Algebra.TensorProduct.includeLeft_apply,
    Algebra.TensorProduct.assoc_tmul, Algebra.TensorProduct.congr_apply, AlgEquiv.refl_toAlgHom,
    Algebra.TensorProduct.map_tmul, AlgHom.coe_id, id_eq, AlgEquiv.coe_toAlgHom,
    Algebra.TensorProduct.comm_tmul, Algebra.TensorProduct.assoc_symm_tmul, AlgEquiv.trans_apply,
    Algebra.TensorProduct.cancelBaseChange_tmul, one_smul,
    Algebra.TensorProduct.cancelBaseChange_symm_tmul]
  rfl

/-- The ring map `S → S'` is faithfully flat. -/
theorem faithfullyFlat_pS :
    letI : Algebra (testRing (f := f) K Rr) (testRing (f := f) K' (RrBC (K := K) K' Rr)) :=
      (pS (f := f) K K' Rr).toAlgebra
    Module.FaithfullyFlat (testRing (f := f) K Rr) (testRing (f := f) K' (RrBC (K := K) K' Rr)) := by
  letI : Algebra (testRing (f := f) K Rr) (testRing (f := f) K' (RrBC (K := K) K' Rr)) :=
    (pS (f := f) K K' Rr).toAlgebra
  let e : testRing (f := f) K' (RrBC (K := K) K' Rr) ≃ₗ[testRing (f := f) K Rr]
      (testRing (f := f) K Rr) ⊗[K] K' :=
    { (eS (f := f) K K' Rr).symm.toLinearEquiv with
      map_smul' := fun s x => by
        have h : (eS (f := f) K K' Rr).symm (pS (f := f) K K' Rr s) = s ⊗ₜ[K] 1 := by
          simp [pS]
        show (eS (f := f) K K' Rr).symm (pS (f := f) K K' Rr s * x) = s • (eS (f := f) K K' Rr).symm x
        rw [map_mul, h]
        exact (Algebra.smul_def s _).symm }
  exact Module.FaithfullyFlat.of_linearEquiv _ _ e

end Equiv


/-- Geometric integrality is stable under base change of fields. -/
theorem isGeometricallyIntegral_baseChange (K' : Type u) [Field K'] [Algebra K K']
    (Rr : Type u) [CommRing Rr] [Algebra K Rr] [Algebra.IsGeometricallyIntegral K Rr] :
    Algebra.IsGeometricallyIntegral K' (K' ⊗[K] Rr) := by
  rw [Algebra.isGeometricallyIntegral_iff_isDomain_tensorProduct]
  intro L _ _
  letI : Algebra K L := ((algebraMap K' L).comp (algebraMap K K')).toAlgebra
  haveI : IsScalarTower K K' L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hd : IsDomain (Rr ⊗[K] L) :=
    (Algebra.isGeometricallyIntegral_iff_isDomain_tensorProduct K Rr).mp inferInstance L
  let e : (K' ⊗[K] Rr) ⊗[K'] L ≃ₐ[K] Rr ⊗[K] L :=
    ((Algebra.TensorProduct.comm K' (K' ⊗[K] Rr) L).restrictScalars K).trans
      (((Algebra.TensorProduct.cancelBaseChange K K' L L Rr).restrictScalars K).trans
        (Algebra.TensorProduct.comm K L Rr))
  exact e.toRingEquiv.toMulEquiv.isDomain

end KLOS.Descent.WE

end
