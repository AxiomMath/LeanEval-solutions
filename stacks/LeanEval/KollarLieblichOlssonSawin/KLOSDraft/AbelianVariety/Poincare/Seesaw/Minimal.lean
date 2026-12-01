module

public import StacksFrontier.Homology.Perfect.PerfectConeDegreeZeroLift
public import StacksFrontier.Homology.Perfect.MinimalModelDegreeZero

set_option maxSynthPendingDepth 3

/-!
# Lifting a degree-zero cocycle over a reduced local ring when the fibres are lines

Let `A` be a reduced local ring and `K` a bounded above complex of flat `A`-modules with
pseudo-coherent image in `D(A)` and `K⁻¹ = 0`.  Suppose that for every field-valued point
`ρ : A → F` the kernel of `K⁰ ⊗ F → K¹ ⊗ F` is a line.  Then every degree-zero cocycle of the
closed fibre lifts to a cocycle of `K`.  (Mumford, *Abelian varieties* §5 Cor. 2 in degree `0`:
on a reduced base constant `h⁰` gives base change.)  The proof takes the minimal model `P` of
`K`: `P⁰` is free of rank one and its differential vanishes modulo every prime, hence vanishes.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open StacksDraft.ConeLift (bcObj bcMap bcUnit)
open scoped TensorProduct

universe u

namespace KLOS.Seesaw

attribute [local instance 10000] HasDerivedCategory.standard

/-- The coordinates of an element killed by the base-change unit are killed by `ρ`. -/
theorem repr_map_eq_zero_of_bcUnit_eq_zero {A S : Type u} [CommRing A] [CommRing S] (ρ : A →+* S)
    {M : ModuleCat.{u} A} [Module.Free A M] [Module.Finite A M] (y : M)
    (h : (bcUnit ρ M).hom y = 0) (i : Module.Free.ChooseBasisIndex A M) :
    ρ ((Module.Free.chooseBasis A M).repr y i) = 0 := by
  classical
  let : Algebra A S := ρ.toAlgebra
  have h' : (1 : S) ⊗ₜ[A] y = 0 := h
  have := congrArg (fun t => (Algebra.TensorProduct.basis S (Module.Free.chooseBasis A M)).repr t i)
    h'
  show (algebraMap A S) _ = 0
  simpa [Algebra.TensorProduct.basis_repr_tmul] using this

/-- An element of a finite free module over a reduced ring which dies in `F ⊗ M` for all
residue fields `F` is zero. -/
theorem eq_zero_of_forall_bcUnit_eq_zero {A : Type u} [CommRing A] [_root_.IsReduced A]
    {M : ModuleCat.{u} A} [Module.Free A M] [Module.Finite A M] (y : M)
    (h : ∀ 𝔮 : PrimeSpectrum A,
      (bcUnit (algebraMap A 𝔮.asIdeal.ResidueField) M).hom y = 0) : y = 0 := by
  classical
  have hmem : ∀ i, (Module.Free.chooseBasis A M).repr y i = 0 := fun i => by
    have : (Module.Free.chooseBasis A M).repr y i ∈ nilradical A := by
      rw [nilradical_eq_sInf, Ideal.mem_sInf]
      intro J hJ
      haveI : J.IsPrime := hJ
      have h1 := repr_map_eq_zero_of_bcUnit_eq_zero (algebraMap A J.ResidueField) y
        (h ⟨J, hJ⟩) i
      exact Ideal.algebraMap_residueField_eq_zero.1 h1
    simpa using this
  rw [← (Module.Free.chooseBasis A M).sum_repr y]
  simp [hmem]

open StacksDraft.MinimalModel in
theorem exists_cocycle_lift_of_reduced_local {A : Type u} [CommRing A] [IsLocalRing A]
    [_root_.IsReduced A] (K : CochainComplex (ModuleCat.{u} A) ℤ) (b : ℤ) [K.IsStrictlyLE b]
    [∀ i, Module.Flat A (K.X i)]
    (hK : StacksDraft.PseudoCoherence.IsPseudoCoherent (DerivedCategory.Q.obj K))
    (hneg : IsZero (K.X (-1)))
    (hdim : ∀ (F : Type u) [Field F] (ρ : A →+* F),
      Module.finrank F (LinearMap.ker ((ModuleCat.extendScalars.{u, u, u} ρ).map (K.d 0 1)).hom)
        = 1)
    (x : bcObj (IsLocalRing.residue A) (K.X 0))
    (hx : (bcMap (IsLocalRing.residue A) (K.d 0 1)).hom x = 0) :
    ∃ c : K.X 0, (K.d 0 1).hom c = 0 ∧ (bcUnit (IsLocalRing.residue A) _).hom c = x := by
  classical
  let ρ := IsLocalRing.residue A
  let k := IsLocalRing.ResidueField A
  obtain ⟨hfin, b', -, P, hPle, ⟨hPX, ⟨eP⟩⟩, -⟩ :=
    StacksDraft.Perfect.exists_unique_boundedAbove_free_complex_representing.{u, u}
      (DerivedCategory.Q.obj K) hK
  let D := CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, u} ρ
  let Kκ := ((ModuleCat.extendScalars.{u, u, u} ρ).mapHomologicalComplex
    (ComplexShape.up ℤ)).obj K
  let Pκ := ((ModuleCat.extendScalars.{u, u, u} ρ).mapHomologicalComplex
    (ComplexShape.up ℤ)).obj P
  have hcomp : IsIso (D.comparison.app K) :=
    CochainComplex.DerivedExtensionScalars.TotalDerivedExtensionScalars.comparison_isIso_of_flat
      D K b
  let eH : ∀ i : ℤ, (DerivedCategory.homologyFunctor (ModuleCat.{u} k) i).obj
      (D.functor.obj (DerivedCategory.Q.obj K)) ≅ Kκ.homology i := fun i =>
    (DerivedCategory.homologyFunctor _ i).mapIso
      (@asIso _ _ _ _ (D.comparison.app K) hcomp ≪≫
        (Iso.refl _ : (CochainComplex.DerivedExtensionScalars.extensionOfScalarsComplexGeneral.{u,
          u, u} ρ).obj K ≅ DerivedCategory.Q.obj Kκ)) ≪≫
    (DerivedCategory.homologyFunctorFactors _ i).app _
  have hKκm : IsZero (Kκ.X (-1)) := (ModuleCat.extendScalars.{u, u, u} ρ).map_isZero hneg
  have hnegκ : IsZero (Kκ.homology (-1)) :=
    StacksDraft.TotalComplexQuasiIso.isZero_homology_of_isZero_X (-1) hKκm
  have hPm : IsZero (P.X (-1)) := by
    obtain ⟨e⟩ := hPX (-1)
    have h0 : Module.finrank k ((DerivedCategory.homologyFunctor (ModuleCat.{u} k) (-1)).obj
        (D.functor.obj (DerivedCategory.Q.obj K))) = 0 := by
      have := ModuleCat.subsingleton_of_isZero (hnegκ.of_iso (eH (-1)))
      exact Module.finrank_zero_of_subsingleton
    refine IsZero.of_iso ?_ e
    rw [h0]
    exact ModuleCat.isZero_of_subsingleton _
  have hfree : ∀ i, Module.Free A (P.X i) := fun i =>
    Module.Free.of_equiv (hPX i).some.toLinearEquiv.symm
  have hfinite : ∀ i, Module.Finite A (P.X i) := fun i =>
    Module.Finite.equiv (hPX i).some.toLinearEquiv.symm
  have hproj : ∀ i, Projective (P.X i) := fun i =>
    ModuleCat.projective_of_free (Module.Free.chooseBasis A (P.X i))
  have hflatP : ∀ i, Module.Flat A (P.X i) := fun _ => inferInstance
  have : P.IsKProjective := CochainComplex.isKProjective_of_projective P b'
  obtain ⟨u, hu⟩ := StacksDraft.Perfect.map_surjective_of_isKProjective P K eP.hom
  have hQu : QuasiIso u :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).1 (by rw [hu]; infer_instance)
  -- base change to an arbitrary field point
  have hKF : ∀ (F : Type u) [Field F] (ρ' : A →+* F),
      IsZero ((((ModuleCat.extendScalars.{u, u, u} ρ').mapHomologicalComplex
        (ComplexShape.up ℤ)).obj K).X (-1)) :=
    fun F _ ρ' => (ModuleCat.extendScalars.{u, u, u} ρ').map_isZero hneg
  have hPF : ∀ (F : Type u) [Field F] (ρ' : A →+* F),
      IsZero ((((ModuleCat.extendScalars.{u, u, u} ρ').mapHomologicalComplex
        (ComplexShape.up ℤ)).obj P).X (-1)) :=
    fun F _ ρ' => (ModuleCat.extendScalars.{u, u, u} ρ').map_isZero hPm
  have hker : ∀ (F : Type u) [Field F] (ρ' : A →+* F),
      Module.finrank F (LinearMap.ker
        ((((ModuleCat.extendScalars.{u, u, u} ρ').mapHomologicalComplex
          (ComplexShape.up ℤ)).obj P).d 0 1).hom) = 1 := by
    intro F _ ρ'
    have huF : QuasiIso (((ModuleCat.extendScalars.{u, u, u} ρ').mapHomologicalComplex
        (ComplexShape.up ℤ)).map u) :=
      StacksDraft.PseudoCoherence.quasiIso_extendScalars_map_of_flat ρ' b' b u
    have hH : IsIso (HomologicalComplex.homologyMap
        (((ModuleCat.extendScalars.{u, u, u} ρ').mapHomologicalComplex
          (ComplexShape.up ℤ)).map u) 0) := by
      rw [← quasiIsoAt_iff_isIso_homologyMap]
      infer_instance
    have e := (homologyZeroEquivKer _ (hPF F ρ')).symm.trans
      ((@asIso _ _ _ _ _ hH).toLinearEquiv.trans (homologyZeroEquivKer _ (hKF F ρ')))
    rw [e.finrank_eq]
    exact hdim F ρ'
  -- the rank of `P⁰` is one
  obtain ⟨e0⟩ := hPX 0
  have hn : Module.finrank k ((DerivedCategory.homologyFunctor (ModuleCat.{u} k) 0).obj
      (D.functor.obj (DerivedCategory.Q.obj K))) = 1 := by
    rw [(eH 0).toLinearEquiv.finrank_eq,
      (homologyZeroEquivKer Kκ hKκm).finrank_eq]
    exact hdim k ρ
  have hrank : ∀ (F : Type u) [Field F] (ρ' : A →+* F),
      Module.finrank F ((((ModuleCat.extendScalars.{u, u, u} ρ').mapHomologicalComplex
        (ComplexShape.up ℤ)).obj P).X 0) = 1 := by
    intro F _ ρ'
    obtain ⟨e0'⟩ := StacksDraft.Perfect.extendScalars_standard_free_iso.{u, u} ρ'
      (Module.finrank k ((DerivedCategory.homologyFunctor (ModuleCat.{u} k) 0).obj
        (D.functor.obj (DerivedCategory.Q.obj K))))
    let eX : (((ModuleCat.extendScalars.{u, u, u} ρ').mapHomologicalComplex
        (ComplexShape.up ℤ)).obj P).X 0 ≅ _ :=
      (ModuleCat.extendScalars.{u, u, u} ρ').mapIso e0 ≪≫ e0'
    rw [eX.toLinearEquiv.finrank_eq, finrank_ulift_fin_fun, hn]
  have hdiff : ∀ (F : Type u) [Field F] (ρ' : A →+* F)
      (y : (((ModuleCat.extendScalars.{u, u, u} ρ').mapHomologicalComplex
        (ComplexShape.up ℤ)).obj P).X 0),
      ((((ModuleCat.extendScalars.{u, u, u} ρ').mapHomologicalComplex
        (ComplexShape.up ℤ)).obj P).d 0 1).hom y = 0 := by
    intro F _ ρ' y
    obtain ⟨e0'⟩ := StacksDraft.Perfect.extendScalars_standard_free_iso.{u, u} ρ'
      (Module.finrank k ((DerivedCategory.homologyFunctor (ModuleCat.{u} k) 0).obj
        (D.functor.obj (DerivedCategory.Q.obj K))))
    let eX : (((ModuleCat.extendScalars.{u, u, u} ρ').mapHomologicalComplex
        (ComplexShape.up ℤ)).obj P).X 0 ≅ _ :=
      (ModuleCat.extendScalars.{u, u, u} ρ').mapIso e0 ≪≫ e0'
    have : Module.Finite F ((((ModuleCat.extendScalars.{u, u, u} ρ').mapHomologicalComplex
        (ComplexShape.up ℤ)).obj P).X 0) := Module.Finite.equiv eX.toLinearEquiv.symm
    exact LinearMap.congr_fun (LinearMap.ker_eq_top.1
      (Submodule.eq_top_of_finrank_eq ((hker F ρ').trans (hrank F ρ').symm))) y
  -- reducedness: the differential out of `P⁰` vanishes
  have hd0 : ∀ q : P.X 0, (P.d 0 1).hom q = 0 := by
    intro q
    haveI : Module.Free A (P.X 1) := hfree 1
    haveI : Module.Finite A (P.X 1) := hfinite 1
    refine eq_zero_of_forall_bcUnit_eq_zero (A := A) (M := P.X 1) _ fun 𝔮 => ?_
    have h1 := hdiff 𝔮.asIdeal.ResidueField (algebraMap A 𝔮.asIdeal.ResidueField)
      ((StacksDraft.ConeLift.bcUnit (algebraMap A 𝔮.asIdeal.ResidueField) (P.X 0)).hom q)
    exact (StacksDraft.ConeLift.bcMap_bcUnit (algebraMap A 𝔮.asIdeal.ResidueField) (P.d 0 1)
      q).symm.trans h1
  -- lifting the cocycle
  have huκ : QuasiIso (((ModuleCat.extendScalars.{u, u, u} ρ).mapHomologicalComplex
      (ComplexShape.up ℤ)).map u) :=
    StacksDraft.PseudoCoherence.quasiIso_extendScalars_map_of_flat ρ b' b u
  obtain ⟨q, -, w, hq⟩ := StacksDraft.QuasiIsoDegreeZero.exists_cocycle_of_quasiIso
    (((ModuleCat.extendScalars.{u, u, u} ρ).mapHomologicalComplex (ComplexShape.up ℤ)).map u)
    (x : Kκ.X 0) hx
  have hw : w = 0 := (ModuleCat.isZero_iff_subsingleton.1 hKκm).elim _ _
  have hq' : ((((ModuleCat.extendScalars.{u, u, u} ρ).mapHomologicalComplex
      (ComplexShape.up ℤ)).map u).f 0).hom q = x := by rw [hq, hw, map_zero]; exact add_zero _
  have hsurj : ∀ t : bcObj ρ (P.X 0), ∃ p : P.X 0, (bcUnit ρ (P.X 0)).hom p = t := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => exact ⟨0, map_zero _⟩
    | tmul r m =>
      obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective r
      refine ⟨a • m, ?_⟩
      show (1 : k) ⊗ₜ[A] (a • m) = (IsLocalRing.residue A a) ⊗ₜ[A] m
      rw [← TensorProduct.smul_tmul]
      congr 1
      simp [Algebra.smul_def]
      rfl
    | add y z hy hz =>
      obtain ⟨p, hp⟩ := hy
      obtain ⟨p', hp'⟩ := hz
      exact ⟨p + p', (map_add _ p p').trans (congrArg₂ (· + ·) hp hp')⟩
  obtain ⟨p, hp⟩ := hsurj q
  refine ⟨(u.f 0).hom p, ?_, ?_⟩
  · have := congrArg (fun m => m.hom p) (u.comm 0 1)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at this
    rw [this, hd0, map_zero]
  · refine Eq.trans ?_ hq'
    rw [← hp]
    rfl

end KLOS.Seesaw

end
