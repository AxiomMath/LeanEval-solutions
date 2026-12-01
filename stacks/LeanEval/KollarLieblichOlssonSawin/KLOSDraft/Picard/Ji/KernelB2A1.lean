module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.KernelB3
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.Kernel.B1
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.PicRestrict
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.NeronLines
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.OD.Calculus
public import StacksFrontier.AlgebraicGeometry.ProjectiveBundle.FibreProjectiveSpace

set_option maxSynthPendingDepth 3

/-!
# Ji, (b2), A1: torsion of `Pic T → Pic T_b` gives a principal multiple of `D'|_T`

Helpers for `exists_principal_multiple_on_T` (`KernelB2.lean`).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical Limits KLOS.Lsim.CiR KLOS.Neron

universe u

namespace KLOS.Ji.A1

section OpenImm

variable {X' T : Scheme.{u}} [IsIntegral X'] [IsLocallyNoetherian X'] [IsIntegral T]
  [IsLocallyNoetherian T] (j : T ⟶ X') [IsOpenImmersion j]

theorem isDominant_openImm : IsDominant j := Stacks.Chow.isDominant_of_isOpenImmersion j

attribute [local instance] isDominant_openImm

/-- The restriction of a divisor of `X'` to the codimension-one points of an open `T`. -/
def pullDiv (D' : Div X') : Div T := fun t =>
  D' ⟨j t.1, by rw [coheight_eq_of_isOpenImmersion j]; exact t.2⟩

theorem ord_stalkMap (s t : T) (c : X'.presheaf.stalk (j s)) :
    X'.ord (stalkToFunctionField (j s) c) (j t) =
      T.ord (stalkToFunctionField s ((j.stalkMap s).hom c)) t := by
  rw [B1.stf_stalkMap_dominant, Stacks.Chow.ord_dominantFunctionFieldMap_of_isOpenImmersion]


theorem mem_closure_iff (t z : T) : z ∈ closure {t} ↔ j z ∈ closure {j t} := by
  rw [← specializes_iff_mem_closure, ← specializes_iff_mem_closure,
    j.isOpenEmbedding.isInducing.specializes_iff]

theorem mem_range_of_mem_closure {y : X'} {z : T} (h : j z ∈ closure {y}) :
    y ∈ Set.range j.base :=
  (specializes_iff_mem_closure.2 h).mem_open j.isOpenEmbedding.isOpen_range ⟨z, rfl⟩

section Loc

variable {Z : Scheme.{u}} [IsIntegral Z] [IsLocallyNoetherian Z] (ι : Z ⟶ T)

theorem isLocEq_iff (D' : Div X') (w : Z) (c : X'.presheaf.stalk (j (ι (genericPoint Z)))) :
    IsLocEq (ι ≫ j) D' w c ↔ IsLocEq ι (pullDiv j D') w ((j.stalkMap (ι (genericPoint Z))).hom c) := by
  unfold IsLocEq
  have hu : IsUnit c ↔ IsUnit ((j.stalkMap (ι (genericPoint Z))).hom c) := by
    haveI : IsIso (j.stalkMap (ι (genericPoint Z))) := inferInstance
    exact (isUnit_map_iff (asIso (j.stalkMap (ι (genericPoint Z)))).commRingCatIsoToRingEquiv c).symm
  refine and_congr hu ?_
  constructor
  · intro h t ht
    have := h ⟨j t.1, by rw [coheight_eq_of_isOpenImmersion j]; exact t.2⟩
      ((mem_closure_iff j _ _).1 ht)
    exact (ord_stalkMap j (ι (genericPoint Z)) t.1 c).symm.trans this
  · intro h y hy
    obtain ⟨t, ht⟩ := mem_range_of_mem_closure j (z := ι w) hy
    have hty : coheight t = 1 := by rw [← coheight_eq_of_isOpenImmersion j, ht]; exact y.2
    have := h ⟨t, hty⟩ ((mem_closure_iff j _ _).2 (by rw [ht]; exact hy))
    have e : y = ⟨j t, by rw [coheight_eq_of_isOpenImmersion j]; exact hty⟩ := Subtype.ext ht.symm
    rw [e]
    exact (ord_stalkMap j (ι (genericPoint Z)) t c).trans this


theorem restrictDiv_comp_open [IsNormal T] [IsNormal Z] [IsClosedImmersion ι]
    [IsClosedImmersion (ι ≫ j)] (D' : Div X') (w : CodimOne Z)
    (hloc : ∃ g, IsLocEq ι (pullDiv j D') w.1 g) :
    restrictDiv (ι ≫ j) D' w = restrictDiv ι (pullDiv j D') w := by
  obtain ⟨g, hg⟩ := hloc
  haveI : IsIso (j.stalkMap (ι (genericPoint Z))) := inferInstance
  set c : X'.presheaf.stalk (j (ι (genericPoint Z))) := (inv (j.stalkMap (ι (genericPoint Z)))).hom g with hc
  have hjc : (j.stalkMap (ι (genericPoint Z))).hom c = g := by
    rw [hc, ← CommRingCat.comp_apply, IsIso.inv_hom_id]; rfl
  have hex : ∃ g' : X'.presheaf.stalk ((ι ≫ j) (genericPoint Z)), IsUnit g' ∧
      ∀ y : CodimOne X', (ι ≫ j) w.1 ∈ closure {y.1} →
        X'.ord (stalkToFunctionField _ g') y.1 = D' y :=
    ⟨c, (isLocEq_iff j ι D' w.1 c).2 (by rw [hjc]; exact hg)⟩
  have hspec := Classical.choose_spec hex
  set c0 := Classical.choose hex with hc0
  have hl : IsLocEq (ι ≫ j) D' w.1 c0 := hspec
  have hl2 := (isLocEq_iff j ι D' w.1 c0).1 hl
  rw [restrictDiv_eq ι (pullDiv j D') w hl2]
  unfold restrictDiv
  rw [dif_pos hex]
  unfold vz
  rw [Scheme.Hom.stalkMap_comp]
  rfl

end Loc

end OpenImm


section PicSide

attribute [local instance] schemePicardGroupAddCommGroup

variable {T Z : Scheme.{u}} [IsIntegral T] [IsLocallyNoetherian T] [IsNormal T]
  [IsIntegral Z] [IsLocallyNoetherian Z] [IsNormal Z] (ι : Z ⟶ T) [IsClosedImmersion ι]

theorem pullbackPicardHom_eq_zero_of_restrict (Dt : Div T) (W : WeilDivisor T)
    (hW : ∀ y : CodimOne T, W.1 (codimOneEquivPrimeDivisor T y) = Dt y)
    (x : T.picardGroup) (hx : picardToWeilDivisorClassGroup T x = (W : weilDivisorClassGroup T))
    (hξ : ι (genericPoint Z) ∉ Dt.supp)
    (hp : (∀ w : CodimOne Z, ∃ g, IsLocEq ι Dt w.1 g) → IsPrincipal Z (restrictDiv ι Dt)) :
    Stacks.SheafOfModules.pullbackPicardHom ι x = 0 := by
  obtain ⟨L, hL, rfl⟩ := Stacks.SheafOfModules.exists_picardClass_eq T.presheaf T.ringCatIsSheaf x
  have hL' : AlgebraicGeometry.SheafOfModules.IsInvertible T.presheaf T.ringCatSheaf.2 L := hL
  haveI hL'' : AlgebraicGeometry.SheafOfModules.IsInvertible T.sheaf.obj T.ringCatSheaf.property L := hL
  have hcl : weilDivisorClassOfInvertibleSheaf T L = (W : weilDivisorClassGroup T) :=
    (weilDivisorClassOfPicardClass_picardClass T L).symm.trans hx
  have hH : HasDivClass L Dt := ⟨W, hW, hcl⟩
  obtain ⟨t, ht, hord⟩ := exists_section_restrictDiv L ι Dt hH hξ
  haveI hNinv : AlgebraicGeometry.SheafOfModules.IsInvertible Z.sheaf.obj Z.ringCatSheaf.property
      ((Scheme.Modules.pullback ι).obj L) := isInvertible_pullback' ι L
  obtain ⟨Wt, hWt⟩ : ∃ Wt : WeilDivisor Z,
      Wt = weilDivisorOfMeromorphicSection Z ((Scheme.Modules.pullback ι).obj L) t ht := ⟨_, rfl⟩
  have hcl2 : weilDivisorClassOfInvertibleSheaf Z ((Scheme.Modules.pullback ι).obj L) =
      (Wt : weilDivisorClassGroup Z) := hWt ▸ weilDivisorClassOfInvertibleSheaf_eq Z _ t ht
  have hD : (Wt : weilDivisorClassGroup Z) = 0 := by
    rw [← isPrincipal_iff_class_eq_zero]
    obtain ⟨f, hf0, hf⟩ := hp fun w => (hord w).1
    refine ⟨f, hf0, fun w => ?_⟩
    rw [hf w, ← (hord w).2, hWt]
    simp
  apply picardToWeilDivisorClassGroup_injective Z
  have e := Stacks.ProjectiveBundleFibre.pullbackPicardHom_picardClassOf ι L hL'
  have e3 : Stacks.SheafOfModules.pullbackPicardHom ι
      (Stacks.SheafOfModules.picardClass T.presheaf T.ringCatIsSheaf L hL) =
      Stacks.WeilCohomology.picardClassOf Z ((Scheme.Modules.pullback ι).obj L)
        (Stacks.WeilCohomology.isInvertible_pullback_obj ι L hL') := e
  rw [e3]
  exact ((weilDivisorClassOfPicardClass_picardClass Z _).trans (hcl2.trans hD)).trans
    (map_zero (picardToWeilDivisorClassGroup Z)).symm

end PicSide


section Assembly

attribute [local instance] schemePicardGroupAddCommGroup

variable {X' T : Scheme.{u}} [IsIntegral X'] [IsLocallyNoetherian X'] [IsIntegral T]
  [IsLocallyNoetherian T] (j : T ⟶ X') [IsOpenImmersion j]

theorem pullDiv_isFin {D' : Div X'} (hfin : D'.IsFin) : (pullDiv j D').IsFin := by
  have hinj : Function.Injective
      (fun t : CodimOne T => (⟨j t.1, by rw [coheight_eq_of_isOpenImmersion j]; exact t.2⟩ :
        CodimOne X')) := by
    intro a b h
    exact Subtype.ext (j.isOpenEmbedding.injective (congrArg Subtype.val h))
  exact (hfin.preimage hinj.injOn).subset fun t ht => ht

theorem not_mem_supp_pullDiv {D' : Div X'} {Z : Scheme.{u}} [IsIntegral Z] [IsLocallyNoetherian Z]
    (ι : Z ⟶ T) (h : (ι ≫ j) (genericPoint Z) ∉ D'.supp) :
    ι (genericPoint Z) ∉ (pullDiv j D').supp := by
  intro hmem
  obtain ⟨y, hy, hcl⟩ := (KLOS.Lsim.CiR.mem_supp_iff _ _).1 hmem
  apply h
  refine (KLOS.Lsim.CiR.mem_supp_iff _ _).2 ⟨⟨j y.1, by rw [coheight_eq_of_isOpenImmersion j]; exact y.2⟩, hy, ?_⟩
  exact (mem_closure_iff j _ _).1 hcl

theorem exists_weil [IsNoetherian T] (Dt : Div T) (hfin : Dt.IsFin) :
    ∃ W : WeilDivisor T, ∀ y : CodimOne T, W.1 (codimOneEquivPrimeDivisor T y) = Dt y := by
  refine ⟨⟨Dt.toPrimeDivisors, ?_⟩, fun y => by simp [Div.toPrimeDivisors]⟩
  rw [mem_weilDivisor_iff_finite_support]
  have : Function.support Dt.toPrimeDivisors =
      (codimOneEquivPrimeDivisor T).symm ⁻¹' Function.support Dt := rfl
  rw [this]
  exact hfin.preimage ((codimOneEquivPrimeDivisor T).symm.injective.injOn)

end Assembly


section Final

attribute [local instance] schemePicardGroupAddCommGroup

variable {k : Type u} [Field k] {m : ℕ} {X' : Scheme.{u}}

theorem exists_principal_multiple
    [IsIntegral X'] [IsLocallyNoetherian X']
    {U T : Scheme.{u}} (j : U ⟶ Pn k m) {π : T ⟶ U} (hS : SettingPn k m U T j π)
    (ιT : T ⟶ X') (hιT : IsOpenImmersion ιT)
    (u : RatPt (j ≫ Pn.toSpec k m)) (hu : SpecKerTorsion π u.1)
    [IsIntegral (fibre π u.1)] [IsLocallyNoetherian (fibre π u.1)]
    [IsClosedImmersion (fibreι π u.1 ≫ ιT)]
    (D' : Div X') (hDfin : D'.IsFin)
    (hξD : (fibreι π u.1 ≫ ιT) (genericPoint (fibre π u.1)) ∉ D'.supp)
    (hD : IsPrincipal (fibre π u.1) (restrictDiv (fibreι π u.1 ≫ ιT) D')) :
    ∃ n : ℕ, 0 < n ∧ ∃ g : X'.functionField, g ≠ 0 ∧
      ∀ x : CodimOne X', x.1 ∈ Set.range ιT.base → X'.ord g x.1 = (n : ℤ) * D' x := by
  haveI := hS.isIntegral_T
  haveI := hS.isLocallyNoetherian_T
  haveI := hS.compactSpace_T
  haveI : IsNoetherian T := ⟨⟩
  haveI : IsNormal T := hS.isNormal_T
  haveI : IsNormal (fibre π u.1) := B1.fibre_isNormal j hS u
  haveI : IsClosedImmersion (fibreι π u.1) := IsClosedImmersion.of_comp (fibreι π u.1) ιT
  haveI := hιT
  set Dt : Div T := pullDiv ιT D' with hDt
  obtain ⟨W, hW⟩ := exists_weil Dt (pullDiv_isFin ιT hDfin)
  have hUFD : ∀ t : T, UniqueFactorizationMonoid (T.presheaf.stalk t) := fun t => by
    haveI : IsRegularLocalRing (T.presheaf.stalk t) := B1.isRegPt_of_settingPn j hS t
    exact IsRegularLocalRing.uniqueFactorizationMonoid _
  obtain ⟨x, hx⟩ := picardToWeilDivisorClassGroup_surjective hUFD (W : weilDivisorClassGroup T)
  have h0 := pullbackPicardHom_eq_zero_of_restrict (fibreι π u.1) Dt W hW x hx
    (not_mem_supp_pullDiv ιT (fibreι π u.1) hξD) (fun hloc => by
      have : restrictDiv (fibreι π u.1) Dt = restrictDiv (fibreι π u.1 ≫ ιT) D' :=
        funext fun w => (restrictDiv_comp_open ιT (fibreι π u.1) D' w (hloc w)).symm
      rw [this]; exact hD)
  obtain ⟨n, hn, hnx⟩ := (isOfFinAddOrder_iff_nsmul_eq_zero).1 (hu x h0)
  have h1 : ((n • W : WeilDivisor T) : weilDivisorClassGroup T) = 0 := by
    have h3 : picardToWeilDivisorClassGroup T (n • x) = 0 :=
      (congrArg (picardToWeilDivisorClassGroup T) hnx).trans (map_zero _)
    rw [map_nsmul, hx] at h3
    rw [QuotientAddGroup.mk_nsmul]
    exact h3
  obtain ⟨f, hf⟩ := (mk_eq_zero_iff T _).1 h1
  set F : T.functionField := (Stacks.Chow.rationalFunctionsEquivFunctionField T).val f with hF
  have hF0 : F ≠ 0 :=
    (f.isUnit.map (Stacks.Chow.rationalFunctionsEquivFunctionField T).val.toRingHom).ne_zero
  haveI : IsDominant ιT := isDominant_openImm ιT
  set E := Stacks.Chow.functionFieldEquiv_openImmersion ιT with hE
  refine ⟨n, hn, E.symm F, by simpa using hF0, ?_⟩
  rintro x ⟨t, ht⟩
  have htc : coheight t = 1 := by rw [← coheight_eq_of_isOpenImmersion ιT, ht]; exact x.2
  have hxe : x = ⟨ιT t, by rw [coheight_eq_of_isOpenImmersion ιT]; exact htc⟩ := Subtype.ext ht.symm
  have h2 := Stacks.Chow.ord_functionFieldEquiv_openImmersion ιT (E.symm F) t
  rw [ht] at h2
  rw [← h2, show E (E.symm F) = F from E.apply_symm_apply F]
  have h3 := congrArg (fun D : WeilDivisor T => D.1 (codimOneEquivPrimeDivisor T ⟨t, htc⟩)) hf
  simp only [principalDivisor_apply, genericPoint_codimOneEquivPrimeDivisor] at h3
  rw [h3, hxe]
  show ((n • W : WeilDivisor T) : PrimeDivisor T → ℤ) _ = _
  rw [AddSubgroup.coe_nsmul, Pi.smul_apply, hW]
  rfl

end Final

end KLOS.Ji.A1

end
