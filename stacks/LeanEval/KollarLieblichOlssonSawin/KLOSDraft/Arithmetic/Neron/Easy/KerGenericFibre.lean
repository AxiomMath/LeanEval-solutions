module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Easy.FibreDivisor
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Easy.BaseU
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Easy.PicU
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Easy.TGeom
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Easy.Horizontal

set_option maxSynthPendingDepth 3

/-!
# The kernel of `Pic T ⟶ Pic T_η` is torsion (node N1)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

universe u

namespace KLOS.Neron

variable {k : Type u} [Field k] {U T : Scheme.{u}} {j : U ⟶ P1 k} {π : T ⟶ U}

attribute [local instance] schemePicardGroupAddCommGroup

/-- The pullback of a Picard class to `T`, followed by the first Chern class. -/
def pullbackChern [IsIntegral T] [IsLocallyNoetherian T] (π : T ⟶ U) :
    U.picardGroup →+ weilDivisorClassGroup T :=
  (picardToWeilDivisorClassGroup T).comp (Stacks.SheafOfModules.pullbackPicardHom π)

/-- The subgroup of `Cl(T)` of classes some positive multiple of which is the first Chern class
of the pullback of a line bundle on `U`. -/
def pullbackTorsionClasses [IsIntegral T] [IsLocallyNoetherian T] (π : T ⟶ U) :
    AddSubgroup (weilDivisorClassGroup T) where
  carrier := {c | ∃ M : ℕ, 0 < M ∧ ∃ y : U.picardGroup, pullbackChern π y = M • c}
  zero_mem' := ⟨1, one_pos, 0, by simp⟩
  add_mem' := by
    rintro _ _ ⟨M₁, hM₁, y₁, h₁⟩ ⟨M₂, hM₂, y₂, h₂⟩
    refine ⟨M₁ * M₂, Nat.mul_pos hM₁ hM₂, M₂ • y₁ + M₁ • y₂, ?_⟩
    rw [(pullbackChern π).map_add, (pullbackChern π).map_nsmul, (pullbackChern π).map_nsmul,
      h₁, h₂, smul_add, smul_smul, smul_smul, mul_comm M₂ M₁]
  neg_mem' := by
    rintro _ ⟨M, hM, y, h⟩
    exact ⟨M, hM, -y, by rw [(pullbackChern π).map_neg, h, smul_neg]⟩

/-- The class of a vertical prime divisor of `T` lies in `pullbackTorsionClasses`. -/
theorem Setting.vertical_mem (h : Setting k U T j π) [IsIntegral T] [IsNoetherian T]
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

theorem weilDivisorEquivFinsupp_toWeilDivisor [IsNoetherian T] (Z : PrimeDivisor T) :
    weilDivisorEquivFinsupp Z.toWeilDivisor = Finsupp.single Z 1 := by
  classical
  ext Z'
  rw [Finsupp.single_apply]
  show (Z.toWeilDivisor : PrimeDivisor T → ℤ) Z' = _
  by_cases hZ : Z' = Z
  · subst hZ; simp [PrimeDivisor.toWeilDivisor_val_self]
  · rw [PrimeDivisor.toWeilDivisor_val_of_ne hZ, if_neg (fun h => hZ h.symm)]

/-- A Weil divisor all of whose components are vertical has class in `pullbackTorsionClasses`. -/
theorem Setting.divisor_mem (h : Setting k U T j π) [IsIntegral T] [IsNoetherian T]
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

theorem Setting.exists_pullback_of_ker_aux (h : Setting k U T j π) [IsIntegral T]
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

/-- **N1, up to torsion in `Pic U`.** A class of `Pic T` trivial on the generic fibre has a positive
multiple which is the pullback of a class of `Pic U`. -/
theorem Setting.exists_pullback_of_ker (h : Setting k U T j π) [IsIntegral T] [IsNoetherian T]
    [IsIntegral U] [IsLocallyNoetherian U] (x : T.picardGroup)
    (hx : Stacks.SheafOfModules.pullbackPicardHom
      (pullback.fst π (U.fromSpecStalk (genericPoint U))) x = 0) :
    ∃ M : ℕ, 0 < M ∧ ∃ y : U.picardGroup,
      Stacks.SheafOfModules.pullbackPicardHom π y = M • x := by
  obtain ⟨L, hL, rfl⟩ := Stacks.SheafOfModules.exists_picardClass_eq T.presheaf T.ringCatIsSheaf x
  exact h.exists_pullback_of_ker_aux L hL hx

end KLOS.Neron

end
