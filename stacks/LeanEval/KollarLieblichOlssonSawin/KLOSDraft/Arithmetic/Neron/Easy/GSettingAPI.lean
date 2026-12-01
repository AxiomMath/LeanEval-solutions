module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.Lnt.GSetting
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Easy.KerGenericFibre
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Easy.FunctionField

set_option maxSynthPendingDepth 3

/-!
# `GSetting` API (generalised base curve)

The remaining `Setting.*` lemmas of `Neron/Easy/{BaseU,TGeom,KerGenericFibre}.lean`, restated for
`GSetting k Cb U T cb j π`.  The old `Setting.ker_genericFibre` (`ker (Pic T → Pic T_η)` is torsion)
needs `Pic U` torsion, which fails for a general base curve `Cb` (e.g. `U = E ∖ {O}` with `E(k)` of
positive rank), so only `exists_pullback_of_ker` (some positive multiple is a pullback from `Pic U`)
is ported.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

universe u

namespace KLOS.Descent.Lnt

open KLOS.Neron

variable {k : Type u} [Field k] {Cb U T : Scheme.{u}} {cb : Cb ⟶ Spec (.of k)}
  {j : U ⟶ Cb} {π : T ⟶ U}

attribute [local instance] schemePicardGroupAddCommGroup

namespace GSetting

variable (h : GSetting k Cb U T cb j π)

include h

theorem irreducibleSpace : IrreducibleSpace U :=
  haveI := h.isIntegral_U
  inferInstance

theorem isClosed_singleton_U [IsIntegral U] {u : U} (hu : u ≠ genericPoint U) :
    IsClosed ({u} : Set U) :=
  AlgebraicGeometry.PlaneConic.isClosed_singleton_of_ne_genericPoint h.topologicalKrullDim_U_le hu

theorem coheight_U_eq_one [IsIntegral U] {u : U} (hu : u ≠ genericPoint U) :
    Order.coheight u = 1 := by
  have hup : (Order.coheight u : WithBot ℕ∞) ≤ 1 :=
    calc (Order.coheight u : WithBot ℕ∞) ≤ Order.krullDim U := by
          letI := specializationOrder U
          exact Order.coheight_le_krullDim u
      _ = topologicalKrullDim U :=
          Stacks.AlgebraicGeometry.AmpleDimensionOne.krullDim_eq_topologicalKrullDim U
      _ ≤ 1 := h.topologicalKrullDim_U_le
  have hlow : (1 : ℕ∞) ≤ Order.coheight u := by
    letI := specializationOrder U
    simpa [show genericPoint U = (⊤ : U) from rfl, Order.coheight_top] using
      Order.coheight_add_one_le (lt_of_le_of_ne le_top hu)
  exact le_antisymm (by exact_mod_cast hup) hlow

theorem uniqueFactorizationMonoid_stalk_U (u : U) :
    UniqueFactorizationMonoid (U.presheaf.stalk u) := by
  haveI := h.isOpenImmersion
  haveI : IsIso (j.stalkMap u) := inferInstance
  haveI := h.isRegular_Cb.isRegularLocalRing_stalk (j.base u)
  have := IsRegularLocalRing.uniqueFactorizationMonoid (Cb.presheaf.stalk (j.base u))
  exact MulEquiv.uniqueFactorizationMonoid
    (asIso (j.stalkMap u)).commRingCatIsoToRingEquiv.toMulEquiv this

theorem uniqueFactorizationMonoid_stalk_T (t : T) :
    UniqueFactorizationMonoid (T.presheaf.stalk t) :=
  haveI := h.isRegular_T.isRegularLocalRing_stalk t
  IsRegularLocalRing.uniqueFactorizationMonoid _

theorem isIrreducible_fibre (u : U) : IsIrreducible (π.base ⁻¹' {u}) := by
  have hc : ConnectedSpace (Scheme.Hom.fiber π u) := h.connected (U.residueField u) _
  haveI := h.smooth
  haveI : SmoothOfRelativeDimension 1 (pullback.snd π (U.fromSpecResidueField u)) :=
    (smoothOfRelativeDimension_isStableUnderBaseChange 1).of_isPullback
      (IsPullback.of_hasPullback π _) h.smooth
  haveI hsm : Smooth (pullback.snd π (U.fromSpecResidueField u)) :=
    SmoothOfRelativeDimension.smooth 1 _
  haveI : IsIntegral (Scheme.Hom.fiber π u) :=
    @Stacks.Chow.isIntegral_of_connectedSpace_of_smooth (U.residueField u) _ _
      (pullback.snd π (U.fromSpecResidueField u)) hsm hc
  haveI : IrreducibleSpace (Scheme.Hom.fiber π u) := inferInstance
  haveI : IrreducibleSpace (π.base ⁻¹' {u}) :=
    Function.Surjective.irreducibleSpace (Scheme.Hom.fiberHomeo π u).continuous
      (Scheme.Hom.fiberHomeo π u).surjective
  exact isIrreducible_iff_irreducibleSpace.mpr inferInstance

/-- The class of a vertical prime divisor of `T` lies in `pullbackTorsionClasses`. -/
theorem vertical_mem [IsIntegral T] [IsNoetherian T]
    [IsIntegral U] [IsLocallyNoetherian U]
    (Z : PrimeDivisor T) (hZ : π.base Z.genericPoint ≠ genericPoint U) :
    ((Z.toWeilDivisor : WeilDivisor T) : weilDivisorClassGroup T) ∈ pullbackTorsionClasses π := by
  haveI := h.smooth
  haveI : Smooth π := SmoothOfRelativeDimension.smooth 1 π
  haveI : IsDominant π := ⟨h.surjective_base.denseRange⟩
  have hθ : π.base (genericPoint T) = genericPoint U :=
    Stacks.Divisors.base_genericPoint_of_isDominant π
  set p := π.base Z.genericPoint with hp
  have hclosed : IsClosed ({p} : Set U) := h.isClosed_singleton_U hZ
  let P : PrimeDivisor U := PrimeDivisor.ofCoheightOne p (h.coheight_U_eq_one hZ)
  have hPgp : P.genericPoint = p := PrimeDivisor.genericPoint_ofCoheightOne p _
  have hP : (P.support : Set U) = {P.genericPoint} := by
    rw [PrimeDivisor.support_eq_closure_genericPoint, hPgp, hclosed.closure_eq]
  haveI hD : Stacks.Divisors.IsEffectiveCartierDivisor P.idealSheaf :=
    PrimeDivisor.isEffectiveCartierDivisor_idealSheaf h.uniqueFactorizationMonoid_stalk_U P
  obtain ⟨m, hm, hmeq⟩ := exists_pullback_class_eq_nsmul π P hP
    (by rw [hPgp]; exact h.isIrreducible_fibre p) (by rw [hPgp]; exact hZ) hθ Z
    (by rw [hPgp])
  exact ⟨m, hm, Stacks.Divisors.picardClass P.idealSheaf, hmeq⟩

/-- A Weil divisor all of whose components are vertical has class in `pullbackTorsionClasses`. -/
theorem divisor_mem [IsIntegral T] [IsNoetherian T]
    [IsIntegral U] [IsLocallyNoetherian U] (D : WeilDivisor T)
    (hD : ∀ Z : PrimeDivisor T, π.base Z.genericPoint = genericPoint U → (D : PrimeDivisor T → ℤ) Z = 0) :
    ((D : WeilDivisor T) : weilDivisorClassGroup T) ∈ pullbackTorsionClasses π := by
  classical
  let B : AddSubgroup (WeilDivisor T) :=
    (pullbackTorsionClasses π).comap (QuotientAddGroup.mk' (principalWeilDivisors T))
  have hB : ∀ f : PrimeDivisor T →₀ ℤ,
      (∀ Z ∈ f.support, π.base Z.genericPoint ≠ genericPoint U) →
        (weilDivisorEquivFinsupp (X := T)).symm f ∈ B := by
    intro f
    induction f using Finsupp.induction with
    | zero => intro _; simp
    | single_add a b f ha hb ih =>
      intro hf
      have haf : a ∈ (Finsupp.single a b + f).support := by
        rw [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_eq_same,
          Finsupp.notMem_support_iff.1 ha, add_zero]
        exact hb
      have hf' : ∀ Z ∈ f.support, π.base Z.genericPoint ≠ genericPoint U := by
        intro Z hZ
        apply hf Z
        rw [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_apply, if_neg]
        · simpa using hZ
        · rintro rfl
          exact ha hZ
      rw [map_add]
      refine B.add_mem ?_ (ih hf')
      have : (weilDivisorEquivFinsupp (X := T)).symm (Finsupp.single a b) = b • a.toWeilDivisor := by
        apply (weilDivisorEquivFinsupp (X := T)).injective
        rw [AddEquiv.apply_symm_apply, map_zsmul, weilDivisorEquivFinsupp_toWeilDivisor,
          Finsupp.smul_single_one]
      rw [this]
      exact B.zsmul_mem (h.vertical_mem a (hf a haf)) b
  have := hB (weilDivisorEquivFinsupp D) (by
    intro Z hZ hZη
    exact (Finsupp.mem_support_iff.1 hZ) (hD Z hZη))
  rw [AddEquiv.symm_apply_apply] at this
  exact this

theorem exists_pullback_of_ker_aux [IsIntegral T]
    [IsNoetherian T] [IsIntegral U] [IsLocallyNoetherian U] (L : T.Modules)
    (hL : Stacks.SheafOfModules.IsInvertible T.presheaf T.ringCatIsSheaf L)
    (hx : Stacks.SheafOfModules.pullbackPicardHom
      (pullback.fst π (U.fromSpecStalk (genericPoint U))) (T.picardClass L hL) = 0) :
    ∃ M : ℕ, 0 < M ∧ ∃ y : U.picardGroup,
      Stacks.SheafOfModules.pullbackPicardHom π y = M • T.picardClass L hL := by
  haveI := h.smooth
  haveI : Smooth π := SmoothOfRelativeDimension.smooth 1 π
  haveI : IsDominant π := ⟨h.surjective_base.denseRange⟩
  haveI hLinv : AlgebraicGeometry.SheafOfModules.IsInvertible T.sheaf.obj
      T.ringCatSheaf.property L := hL
  have h0 : Stacks.SheafOfModules.pullbackPicardClass
      (pullback.fst π (Stacks.EtaleCohomology.genericPointInclusion U)) L hL = 0 :=
    (Stacks.SheafOfModules.pullbackPicardHom_picardClass _ L hL).symm.trans hx
  obtain ⟨σ, hσ, hσh⟩ := exists_horizontal_stalk π L hL h0
  haveI : L.IsQuasicoherent := isQuasicoherent_of_isInvertible L
  have hs := isRegularMeromorphicSection_meromorphicSectionOfGenericStalk T L hσ.injective
  obtain ⟨D, hDdef⟩ : ∃ D : WeilDivisor T,
      D = weilDivisorOfMeromorphicSection T L (meromorphicSectionOfGenericStalk T L σ) hs :=
    ⟨_, rfl⟩
  have hc1 : weilDivisorClassOfPicardClass T (T.picardClass L hL) =
      ((D : WeilDivisor T) : weilDivisorClassGroup T) :=
    (weilDivisorClassOfPicardClass_picardClass T L).trans
      (hDdef ▸ weilDivisorClassOfInvertibleSheaf_eq T L _ hs)
  have hDvert : ∀ Z : PrimeDivisor T, π.base Z.genericPoint = genericPoint U →
      (D : PrimeDivisor T → ℤ) Z = 0 := by
    intro Z hZ
    obtain ⟨m, hm, hmσ⟩ := hσh Z.genericPoint hZ
    rw [hDdef]
    show orderOfVanishingMeromorphic T L (meromorphicSectionOfGenericStalk T L σ) hs Z = 0
    rw [orderOfVanishingMeromorphic_eq_ord_of_isCoordinateAt L _ hs Z σ rfl 1
      ⟨m, hm, by rw [one_smul, hmσ]⟩]
    rw [Scheme.ord_eq_iff Z.coheight_genericPoint one_ne_zero, map_one]
    simp
  obtain ⟨M, hM, y, hy⟩ := h.divisor_mem D hDvert
  refine ⟨M, hM, y, ?_⟩
  haveI : IsNormal T := h.isNormal_T
  apply picardToWeilDivisorClassGroup_injective T
  show pullbackChern π y = _
  rw [hy]
  exact ((map_nsmul (picardToWeilDivisorClassGroup T) M (T.picardClass L hL)).trans
    (congrArg (M • ·) hc1)).symm

/-- **N1, up to `Pic U`.** A class of `Pic T` trivial on the generic fibre has a positive
multiple which is the pullback of a class of `Pic U`. -/
theorem exists_pullback_of_ker [IsIntegral T] [IsNoetherian T]
    [IsIntegral U] [IsLocallyNoetherian U] (x : T.picardGroup)
    (hx : Stacks.SheafOfModules.pullbackPicardHom
      (pullback.fst π (U.fromSpecStalk (genericPoint U))) x = 0) :
    ∃ M : ℕ, 0 < M ∧ ∃ y : U.picardGroup,
      Stacks.SheafOfModules.pullbackPicardHom π y = M • x := by
  obtain ⟨L, hL, rfl⟩ := Stacks.SheafOfModules.exists_picardClass_eq T.presheaf T.ringCatIsSheaf x
  exact h.exists_pullback_of_ker_aux L hL hx

/-- The function field of `U` has characteristic `0` when `k` does. -/
theorem charZero_functionField [CharZero k] :
    CharZero (@Scheme.functionField U h.irreducibleSpace) := by
  haveI := h.isOpenImmersion
  haveI := h.isIntegral_U
  exact charZero_functionField_of_hom (X := U) (j ≫ cb)

/-- The function field of `U` is essentially of finite type over `ℚ` when `k` is. -/
theorem functionField_essFiniteType [CharZero k] (hk : Algebra.EssFiniteType ℚ k) :
    letI := h.isIntegral_U
    haveI := h.charZero_functionField
    Algebra.EssFiniteType ℚ (@Scheme.functionField U h.irreducibleSpace) := by
  haveI := h.isOpenImmersion
  letI := h.isIntegral_U
  haveI := h.charZero_functionField
  haveI := h.smooth_cb
  haveI : LocallyOfFiniteType (j ≫ cb) := inferInstance
  letI := (functionFieldHom (j ≫ cb)).toAlgebra
  haveI : IsScalarTower ℚ k U.functionField := inferInstance
  haveI := essFiniteType_functionField (j ≫ cb)
  exact Algebra.EssFiniteType.comp ℚ k _

end GSetting

end KLOS.Descent.Lnt

end
