module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.Poincare.Seesaw.Minimal
public import StacksFrontier.Homology.Perfect.TwoFaceDegreeZeroLift

set_option maxSynthPendingDepth 3

/-!
# Lifting a degree-zero cocycle of a fibre over a reduced ring (global form)

`exists_cocycle_lift_of_reduced_int`: transport of `Minimal.lean` from the local ring `A_𝔭` to
`A`, for a bounded above complex of flat `A`-modules with perfect image.  The `ℕ`-indexed form
`exists_cocycle_lift_of_reduced_nat` is the one consumed by Čech complexes.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open StacksDraft.ConeLift
open StacksDraft.Perfect (IsPerfect)
open scoped TensorProduct

universe u

namespace KLOS.Seesaw

attribute [local instance 10000] HasDerivedCategory.standard

variable {A : Type u} [CommRing A]


/-- Kernels of intertwined linear maps over a field have the same dimension. -/
theorem finrank_ker_eq_of_comm {F : Type u} [Field F] {M N M' N' : Type u} [AddCommGroup M]
    [AddCommGroup N] [AddCommGroup M'] [AddCommGroup N'] [Module F M] [Module F N] [Module F M']
    [Module F N'] (f1 : M →ₗ[F] N) (f2 : M' →ₗ[F] N') (e0 : M ≃ₗ[F] M') (e1 : N ≃ₗ[F] N')
    (h : ∀ m, f2 (e0 m) = e1 (f1 m)) :
    Module.finrank F (LinearMap.ker f2) = Module.finrank F (LinearMap.ker f1) := by
  have hker : LinearMap.ker f2 = (LinearMap.ker f1).map e0.toLinearMap := by
    ext y
    simp only [LinearMap.mem_ker, Submodule.mem_map, LinearEquiv.coe_coe]
    constructor
    · intro hy
      refine ⟨e0.symm y, ?_, by simp⟩
      have := h (e0.symm y)
      rw [LinearEquiv.apply_symm_apply, hy] at this
      exact e1.injective (by rw [← this, map_zero])
    · rintro ⟨m, hm, rfl⟩
      rw [h, hm, map_zero]
  rw [hker]
  exact (e0.submoduleMap (LinearMap.ker f1)).finrank_eq.symm

theorem exists_cocycle_lift_of_reduced_int (𝔭 : Ideal A) [𝔭.IsPrime] [_root_.IsReduced A]
    (C : CochainComplex (ModuleCat.{u} A) ℤ) (b : ℤ) [C.IsStrictlyLE b]
    [∀ i, Module.Flat A (C.X i)] (hneg : IsZero (C.X (-1)))
    (hCp : IsPerfect (DerivedCategory.Q.obj C))
    (hdim : ∀ (F : Type u) [Field F] (ρ : A →+* F), RingHom.ker ρ ≤ 𝔭 →
      Module.finrank F (LinearMap.ker ((ModuleCat.extendScalars.{u, u, u} ρ).map (C.d 0 1)).hom)
        = 1)
    (x : bcObj (algebraMap A 𝔭.ResidueField) (C.X 0))
    (hx : (bcMap (algebraMap A 𝔭.ResidueField) (C.d 0 1)).hom x = 0) :
    ∃ c : C.X 0, (C.d 0 1).hom c = 0 ∧ ∃ s : A, s ∉ 𝔭 ∧
      (bcUnit (algebraMap A 𝔭.ResidueField) _).hom c = s • x := by
  classical
  let A' := Localization.AtPrime 𝔭
  let ψ : A →+* A' := algebraMap A A'
  let res : A' →+* 𝔭.ResidueField := IsLocalRing.residue A'
  let ρ := algebraMap A 𝔭.ResidueField
  let G := ModuleCat.extendScalars.{u, u, u} ψ
  have : G.Additive := StacksDraft.ConeLift.extendScalars_additive ψ
  let E : ModuleCat.extendScalars.{u, u, u} ρ ≅ G ⋙ ModuleCat.extendScalars.{u, u, u} res :=
    ModuleCat.extendScalarsComp ψ res
  let eh : ∀ M : ModuleCat.{u} A, bcObj ρ M →+ bcObj res (G.obj M) := fun M =>
    (E.hom.app M).hom.toAddMonoidHom
  let ei : ∀ M : ModuleCat.{u} A, bcObj res (G.obj M) →+ bcObj ρ M := fun M =>
    (E.inv.app M).hom.toAddMonoidHom
  have Ehi : ∀ (M : ModuleCat.{u} A) (t : bcObj res (G.obj M)), eh M (ei M t) = t := fun M t =>
    congrArg (fun m => m.hom t) (E.inv_hom_id_app M)
  have Eih : ∀ (M : ModuleCat.{u} A) (t : bcObj ρ M), ei M (eh M t) = t := fun M t =>
    congrArg (fun m => m.hom t) (E.hom_inv_id_app M)
  have Ehnat : ∀ {M N : ModuleCat.{u} A} (f : M ⟶ N) (t : bcObj ρ M),
      eh N ((bcMap ρ f).hom t) = (bcMap res (G.map f)).hom (eh M t) := fun f t =>
    congrArg (fun m => m.hom t) (E.hom.naturality f)
  have Eunit : ∀ (M : ModuleCat.{u} A) (m : M),
      eh M ((bcUnit ρ M).hom m) = (bcUnit res (G.obj M)).hom ((bcUnit ψ M).hom m) :=
    fun M m => ModuleCat.extendScalarsComp_hom_app_one_tmul ψ res M m
  have Esmul : ∀ (M : ModuleCat.{u} A) (a : A) (t : bcObj ρ M),
      eh M (a • t) = ψ a • eh M t := fun M a t =>
    (E.hom.app M).hom.map_smul (ρ a) t
  let C' := (G.mapHomologicalComplex (ComplexShape.up ℤ)).obj C
  have : ∀ i, Module.Flat A' (C'.X i) := fun i => flat_extendScalars_obj (C.X i)
  have : CochainComplex.IsStrictlyLE C' b := (CochainComplex.isStrictlyLE_iff C' b).2
    fun i hi => G.map_isZero (CochainComplex.isZero_of_isStrictlyLE C b i hi)
  have hCp' := isPerfect_extendScalars ψ C b hCp
  have hKpc : StacksDraft.PseudoCoherence.IsPseudoCoherent (DerivedCategory.Q.obj C') :=
    ((StacksDraft.Perfect.isPerfect_iff_pseudoCoherent_and_finiteTorDimension.{u, u} _).1.mp
      hCp').1
  have hneg' : IsZero (C'.X (-1)) := G.map_isZero hneg
  have hred : _root_.IsReduced A' := inferInstance
  have hdim' : ∀ (F : Type u) [Field F] (ρ' : A' →+* F),
      Module.finrank F (LinearMap.ker ((ModuleCat.extendScalars.{u, u, u} ρ').map
        (C'.d 0 1)).hom) = 1 := by
    intro F _ ρ'
    have hle : RingHom.ker (ρ'.comp ψ) ≤ 𝔭 := by
      intro z hz
      have h1 : ψ z ∈ RingHom.ker ρ' := hz
      have h2 : ψ z ∈ IsLocalRing.maximalIdeal A' :=
        IsLocalRing.le_maximalIdeal (RingHom.ker_ne_top ρ') h1
      exact (IsLocalization.AtPrime.to_map_mem_maximal_iff A' 𝔭 z).1 h2
    have h := hdim F (ρ'.comp ψ) hle
    let E' := ModuleCat.extendScalarsComp ψ ρ'
    rw [← h]
    refine finrank_ker_eq_of_comm _ _ (E'.app (C.X 0)).toLinearEquiv (E'.app (C.X 1)).toLinearEquiv ?_
    intro m
    exact (congrArg (fun φ => φ.hom m) (E'.hom.naturality (C.d 0 1))).symm
  have hx' : (bcMap res (C'.d 0 1)).hom (eh _ x) = 0 := by
    show (bcMap res (G.map (C.d 0 1))).hom (eh _ x) = 0
    rw [← Ehnat, hx, map_zero]
  obtain ⟨c', hc'd, hc'x⟩ := exists_cocycle_lift_of_reduced_local C' b hKpc hneg' hdim' (eh _ x)
    hx'
  -- clearing denominators, in the honest tensor product `A_𝔭 ⊗_A C^i`
  let e : ∀ M : ModuleCat.{u} A, G.obj M ≃ₗ[A'] TensorProduct A A' M := fun M =>
    StacksDraft.TorAmplitude.FaithfullyFlat.extendScalarsCarrierEquiv A A' M
  have he1 : ∀ (M : ModuleCat.{u} A) (m : M), e M ((bcUnit ψ M).hom m) = (1 : A') ⊗ₜ m :=
    fun _ _ => rfl
  have hloc : ∀ M : ModuleCat.{u} A,
      IsLocalizedModule 𝔭.primeCompl (TensorProduct.mk A A' M 1) := fun M => by
    rw [isLocalizedModule_iff_isBaseChange 𝔭.primeCompl A']
    exact TensorProduct.isBaseChange A M A'
  obtain ⟨⟨c₀, s⟩, hs⟩ := IsLocalizedModule.surj 𝔭.primeCompl
    (TensorProduct.mk A A' (C.X 0) 1) (e _ c')
  have hs' : ψ s • c' = (bcUnit ψ (C.X 0)).hom c₀ := by
    apply (e _).injective
    rw [he1, map_smul]
    exact (algebraMap_smul A' (s : A) (e _ c')).trans hs
  have hd₀ : TensorProduct.mk A A' (C.X 1) 1 ((C.d 0 1).hom c₀) =
      TensorProduct.mk A A' (C.X 1) 1 0 := by
    rw [map_zero]
    show (1 : A') ⊗ₜ[A] (C.d 0 1).hom c₀ = 0
    rw [← he1, ← bcMap_bcUnit, ← hs']
    show e _ ((C'.d 0 1).hom (ψ s • c')) = 0
    rw [map_smul, hc'd, smul_zero, map_zero]
  obtain ⟨t, ht⟩ := IsLocalizedModule.exists_of_eq (S := 𝔭.primeCompl)
    (f := TensorProduct.mk A A' (C.X 1) 1) hd₀
  refine ⟨(t : A) • c₀, ?_, (t : A) * s, 𝔭.primeCompl.mul_mem t.2 s.2, ?_⟩
  · rw [map_smul]; simpa [Submonoid.smul_def] using ht
  · have himg : eh _ ((bcUnit ρ (C.X 0)).hom c₀) = eh _ ((s : A) • x) := by
      rw [Eunit, ← hs', Esmul, map_smul]
      exact congrArg (ψ s • ·) hc'x
    have := congrArg (ei _) himg
    rw [Eih, Eih] at this
    rw [map_smul, this, smul_smul]

/-- The differential of the extension by zero vanishes on an element iff `K.d n m` vanishes on its
transport to `K.X n`. -/
private theorem ext_d_apply_eq_zero_iff' (K : CochainComplex (ModuleCat.{u} A) ℕ) (n m : ℕ)
    (i j : ℤ) (hi : (n : ℤ) = i) (hj : (m : ℤ) = j)
    (z : ((ComplexShape.embeddingUpNat.extendFunctor _).obj K).X i) :
    (((ComplexShape.embeddingUpNat.extendFunctor _).obj K).d i j).hom z = 0 ↔
      (K.d n m).hom ((StacksDraft.ConeLift.extXIso K n i hi).hom z) = 0 := by
  rw [StacksDraft.ConeLift.ext_d_eq K n m i j hi hj]
  change (StacksDraft.ConeLift.extXIso K m j hj).inv ((K.d n m).hom
    ((StacksDraft.ConeLift.extXIso K n i hi).hom z)) = 0 ↔ _
  exact (StacksDraft.ConeLift.extXIso K m j hj).toLinearEquiv.symm.map_eq_zero_iff

private theorem bcMap_ext_d_apply' {S : Type u} [CommRing S] (ρ : A →+* S)
    (K : CochainComplex (ModuleCat.{u} A) ℕ) (n m : ℕ)
    (i j : ℤ) (hi : (n : ℤ) = i) (hj : (m : ℤ) = j)
    (z : bcObj ρ (((ComplexShape.embeddingUpNat.extendFunctor _).obj K).X i)) :
    (bcMap ρ (((ComplexShape.embeddingUpNat.extendFunctor _).obj K).d i j)).hom z =
      (bcMap ρ (StacksDraft.ConeLift.extXIso K m j hj).inv).hom
        ((bcMap ρ (K.d n m)).hom ((bcMap ρ (StacksDraft.ConeLift.extXIso K n i hi).hom).hom z)) := by
  rw [StacksDraft.ConeLift.ext_d_eq K n m i j hi hj, bcMap_comp₃_apply]

theorem exists_cocycle_lift_of_reduced_nat (𝔭 : Ideal A) [𝔭.IsPrime] [_root_.IsReduced A]
    (C : CochainComplex (ModuleCat.{u} A) ℕ) (b : ℕ) (hCb : ∀ n, b ≤ n → IsZero (C.X n))
    [∀ n, Module.Flat A (C.X n)]
    (hCp : IsPerfect (DerivedCategory.Q.obj ((ComplexShape.embeddingUpNat.extendFunctor _).obj C)))
    (hdim : ∀ (F : Type u) [Field F] (ρ : A →+* F), RingHom.ker ρ ≤ 𝔭 →
      Module.finrank F (LinearMap.ker ((ModuleCat.extendScalars.{u, u, u} ρ).map (C.d 0 1)).hom)
        = 1)
    (x : bcObj (algebraMap A 𝔭.ResidueField) (C.X 0))
    (hx : (bcMap (algebraMap A 𝔭.ResidueField) (C.d 0 1)).hom x = 0) :
    ∃ c : C.X 0, (C.d 0 1).hom c = 0 ∧ ∃ s : A, s ∉ 𝔭 ∧
      (bcUnit (algebraMap A 𝔭.ResidueField) _).hom c = s • x := by
  let E := ComplexShape.embeddingUpNat.extendFunctor (ModuleCat.{u} A)
  have := StacksDraft.ConeLift.isStrictlyLE_ext C b hCb
  have : ∀ i, Module.Flat A ((E.obj C).X i) := StacksDraft.ConeLift.flat_ext_X C
  have hdim' : ∀ (F : Type u) [Field F] (ρ : A →+* F), RingHom.ker ρ ≤ 𝔭 →
      Module.finrank F (LinearMap.ker ((ModuleCat.extendScalars.{u, u, u} ρ).map
        ((E.obj C).d 0 1)).hom) = 1 := by
    intro F _ ρ hρ
    rw [← hdim F ρ hρ]
    refine finrank_ker_eq_of_comm _ _
      ((ModuleCat.extendScalars.{u, u, u} ρ).mapIso
        (StacksDraft.ConeLift.extXIso C 0 0 rfl)).symm.toLinearEquiv
      ((ModuleCat.extendScalars.{u, u, u} ρ).mapIso
        (StacksDraft.ConeLift.extXIso C 1 1 rfl)).symm.toLinearEquiv ?_
    intro m
    have h1 : (E.obj C).d 0 1 = (StacksDraft.ConeLift.extXIso C 0 0 rfl).hom ≫ C.d 0 1 ≫
        (StacksDraft.ConeLift.extXIso C 1 1 rfl).inv :=
      StacksDraft.ConeLift.ext_d_eq C 0 1 0 1 rfl rfl
    have hh : ∀ m' : (ModuleCat.extendScalars.{u, u, u} ρ).obj (C.X 0),
        ((ModuleCat.extendScalars.{u, u, u} ρ).map
          (StacksDraft.ConeLift.extXIso C 0 0 rfl).hom).hom
          (((ModuleCat.extendScalars.{u, u, u} ρ).map
            (StacksDraft.ConeLift.extXIso C 0 0 rfl).inv).hom m') = m' := fun m' =>
      StacksDraft.ConeLift.bcMap_hom_inv_apply ρ (StacksDraft.ConeLift.extXIso C 0 0 rfl) m'
    rw [h1]
    simp only [Functor.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply]
    exact congrArg _ (congrArg _ (hh m))
  obtain ⟨c, hcd, s, hs, hcx⟩ := exists_cocycle_lift_of_reduced_int 𝔭 (E.obj C) (b : ℤ)
    (StacksDraft.ConeLift.isZero_ext_X_neg C) hCp hdim'
    ((bcMap (algebraMap A 𝔭.ResidueField) (StacksDraft.ConeLift.extXIso C 0 0 rfl).inv).hom x)
    (by rw [bcMap_ext_d_apply' _ C 0 1 0 1 rfl rfl, bcMap_hom_inv_apply, hx, map_zero])
  refine ⟨(StacksDraft.ConeLift.extXIso C 0 0 rfl).hom.hom c, ?_, s, hs, ?_⟩
  · exact (ext_d_apply_eq_zero_iff' C 0 1 0 1 rfl rfl _).1 hcd
  · rw [← bcMap_bcUnit, hcx, map_smul, bcMap_hom_inv_apply]

end KLOS.Seesaw

end
