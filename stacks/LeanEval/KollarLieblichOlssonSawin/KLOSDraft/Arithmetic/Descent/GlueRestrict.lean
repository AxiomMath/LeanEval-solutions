module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.Lnt.Etale.Vertical
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.GlueG1b
public import StacksFrontier.AlgebraicGeometry.Divisors.WeilDivisorClass.RestrictMeromorphic
public import StacksFrontier.AlgebraicGeometry.Divisors.WeilDivisorClass.FirstChernClassInjective

set_option maxSynthPendingDepth 3

/-!
# G2c: `Pic(S) → Pic(T)` for an open `T ⊆ S` regular integral Noetherian is onto with f.g. kernel

The first Chern class commutes with restriction to an open immersion (general complement, via
`orderOfVanishingMeromorphic_restrict`), so `pullbackPicardHom ι` corresponds to `restrictClass ι`
under `Pic ≅ Cl`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.OpenWeilRestriction

universe u

namespace KLOS.Descent.Glue

attribute [local instance] schemePicardGroupAddCommGroup

variable {X Y : Scheme.{u}} (j : X ⟶ Y) [IsOpenImmersion j] [IsIntegral X] [IsIntegral Y]
  [IsNoetherian X] [IsNoetherian Y] [IsDominant j]

/-- `c₁` commutes with restriction to an open subscheme. -/
theorem restrictClass_weilDivisorClassOfInvertibleSheaf (L : Y.Modules)
    [SheafOfModules.IsInvertible Y.sheaf.obj Y.ringCatSheaf.property L]
    [SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property (L.restrict j)] :
    restrictClass j (weilDivisorClassOfInvertibleSheaf Y L) =
      weilDivisorClassOfInvertibleSheaf X (L.restrict j) := by
  obtain ⟨s, hs⟩ := exists_isRegularMeromorphicSection_of_isIntegral Y L
  rw [weilDivisorClassOfInvertibleSheaf_eq Y L s hs,
    weilDivisorClassOfInvertibleSheaf_eq X (L.restrict j) (restrictMeromorphicSection j L s)
      (isRegularMeromorphicSection_restrictMeromorphicSection j L s hs), restrictClass_mk]
  congr 1
  refine Subtype.ext (funext fun W => ?_)
  rw [restrictWeil_apply, weilDivisorOfMeromorphicSection_apply,
    weilDivisorOfMeromorphicSection_apply]
  exact (orderOfVanishingMeromorphic_restrict j L s hs (primeDivisorMap j W) W
    (by simp)).symm

/-- Restriction along an open immersion is the module pullback (as in
`Stacks.AmplePullbackPart1.restrictIsoPullback`). -/
def restrictIsoModulePullback (L : Y.Modules) :
    L.restrict j ≅ (RingedSpaceModuleAdjunction.modulePullback j.toLRSHom.toShHom).obj L :=
  (Scheme.Modules.restrictFunctorIsoPullback j).app L

/-- `c₁` commutes with `pullbackPicardHom` along an open immersion. -/
theorem picardToWeil_pullbackPicardHom (x : Y.picardGroup) :
    picardToWeilDivisorClassGroup X (Stacks.SheafOfModules.pullbackPicardHom j x) =
      restrictClass j (picardToWeilDivisorClassGroup Y x) := by
  obtain ⟨L, hL, rfl⟩ := Stacks.SheafOfModules.exists_picardClass_eq Y.presheaf Y.ringCatIsSheaf x
  have h1 := Stacks.SheafOfModules.pullbackPicardHom_picardClass j L hL
  refine (congrArg (picardToWeilDivisorClassGroup X) h1).trans ?_
  have hLa : SheafOfModules.IsInvertible Y.sheaf.obj Y.ringCatSheaf.property L := hL.toAlgebraicGeometry
  show weilDivisorClassOfPicardClass X _ = restrictClass j (weilDivisorClassOfPicardClass Y _)
  erw [weilDivisorClassOfPicardClass_picardClass Y L]
  unfold Stacks.SheafOfModules.pullbackPicardClass
  erw [weilDivisorClassOfPicardClass_picardClass X]
  haveI hMst : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatIsSheaf
      ((RingedSpaceModuleAdjunction.modulePullback j.toLRSHom.toShHom).obj L) :=
    Stacks.RingedSpace.modulePullback_isInvertible _ L
  haveI hRst : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatIsSheaf (Scheme.Modules.restrict (show Y.Modules from L) j) :=
    Stacks.SheafOfModules.isInvertible_of_iso _ _ (restrictIsoModulePullback j (show Y.Modules from L)).symm
  haveI hMa : SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property
      ((RingedSpaceModuleAdjunction.modulePullback j.toLRSHom.toShHom).obj L) :=
    hMst.toAlgebraicGeometry
  haveI hRa : SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property (Scheme.Modules.restrict (show Y.Modules from L) j) :=
    hRst.toAlgebraicGeometry
  rw [restrictClass_weilDivisorClassOfInvertibleSheaf j (show Y.Modules from L)]
  exact weilDivisorClassOfInvertibleSheaf_congr _ _
    (restrictIsoModulePullback j (show Y.Modules from L)).symm

/-- Restriction `Pic X → Pic V` to an open subscheme is onto when the stalks of `X` are UFDs
(proof of `surjective_pullbackPicardHom_of_smooth`, with the UFD hypothesis made explicit). -/
theorem surjective_pullbackPicardHom_of_ufd {X V : Scheme.{u}} [IsLocallyNoetherian X]
    (hX : ∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x))
    (i : V ⟶ X) [IsOpenImmersion i] :
    Function.Surjective (Stacks.SheafOfModules.pullbackPicardHom i) := by
  intro y
  let W : X.Opens := i.opensRange
  let e : V ≅ W.toScheme := i.isoOpensRange
  have he : e.hom ≫ W.ι = i := i.isoOpensRange_hom_ι
  obtain ⟨L, hL, hLy⟩ := Stacks.SheafOfModules.exists_picardClass_eq
    W.toScheme.presheaf W.toScheme.ringCatIsSheaf (Stacks.SheafOfModules.pullbackPicardHom e.inv y)
  have : AlgebraicGeometry.SheafOfModules.IsInvertible W.toScheme.sheaf.obj
      W.toScheme.ringCatSheaf.property L := hL
  obtain ⟨L', hL', ⟨e'⟩⟩ :=
    AlgebraicGeometry.exists_isInvertible_pullback_iso_of_isLocallyNoetherian
      W L fun x _ => hX x
  have hL'' : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatIsSheaf L' :=
    Stacks.SheafOfModules.IsInvertible.ofAlgebraicGeometry _ _ _ hL'
  refine ⟨X.picardClass L' hL'', ?_⟩
  have h1 : Stacks.SheafOfModules.pullbackPicardHom W.ι (X.picardClass L' hL'') =
      Stacks.SheafOfModules.picardClass W.toScheme.presheaf W.toScheme.ringCatIsSheaf L hL :=
    (Stacks.SheafOfModules.pullbackPicardHom_picardClass W.ι L' hL'').trans
      ((Stacks.SheafOfModules.picardClass_eq_iff _ _ _ _ _ _).mpr ⟨e'.symm⟩)
  rw [← he, Stacks.SheafOfModules.pullbackPicardHom_comp_apply, h1, hLy,
    ← Stacks.SheafOfModules.pullbackPicardHom_comp_apply, e.hom_inv_id,
    Stacks.SheafOfModules.pullbackPicardHom_id]
  rfl

open KLOS.Descent.Lnt.Vertical in
/-- **G2c.** For an open `T ⊆ S`, `S` regular integral Noetherian, `Pic(S) → Pic(T)` is onto and its
kernel is finitely generated (by the vertical prime divisors). -/
theorem pic_restrict_surj_fgker {S T : Scheme.{u}} (ι : T ⟶ S) [IsOpenImmersion ι] [IsIntegral S]
    [IsNoetherian S] [Nonempty T] (hS : IsRegular S) :
    Function.Surjective (Stacks.SheafOfModules.pullbackPicardHom ι) ∧
      (Stacks.SheafOfModules.pullbackPicardHom ι : S.picardGroup →+ T.picardGroup).ker.FG := by
  classical
  haveI : IsDominant ι := isDominant_of_isOpenImmersion' ι
  haveI : IsIntegral T := isIntegral_of_isOpenImmersion ι
  haveI : IsLocallyNoetherian S := (((isRegular_tfae S).out 1 2).mp hS : _ ∧ _).1
  have hT := isRegular_of_isOpenImmersion ι hS
  haveI : IsLocallyNoetherian T := (((isRegular_tfae T).out 1 2).mp hT : _ ∧ _).1
  haveI : IsNoetherian T := isNoetherian_of_isOpenImmersion ι
  have hUFD : ∀ (X : Scheme.{u}), IsRegular X → ∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x) := by
    intro X hX x
    obtain ⟨-, hreg⟩ := ((isRegular_tfae X).out 1 2).mp hX
    haveI := hreg x
    exact IsRegularLocalRing.uniqueFactorizationMonoid _
  haveI : IsNormal S := isNormal_of_isRegular S hS
  haveI : IsNormal T := isNormal_of_isRegular T hT
  refine ⟨surjective_pullbackPicardHom_of_ufd (hUFD S hS) ι, ?_⟩
  have hinjT := picardToWeilDivisorClassGroup_injective T
  have hsurjS := picardToWeilDivisorClassGroup_surjective (hUFD S hS)
  have hinjS := picardToWeilDivisorClassGroup_injective S
  let eS := AddEquiv.ofBijective (picardToWeilDivisorClassGroup S) ⟨hinjS, hsurjS⟩
  have hfinZ := finite_primeDivisors_outside ι
  haveI : Fintype hfinZ.toFinset := inferInstance
  have hker := ker_restrictClass ι (ι := hfinZ.toFinset) (fun i => i.1)
    Subtype.val_injective (fun Z' => by simp)
  have hfg : (restrictClass ι).ker.FG := by
    rw [hker]
    exact AddSubgroup.isAddFG_iff.2 ⟨Finset.univ.image fun i : hfinZ.toFinset =>
      ((primeWeil i.1 : WeilDivisor S) : weilDivisorClassGroup S), by
      simp [AddSubgroup.closure, Finset.coe_image]⟩
  have heq : (Stacks.SheafOfModules.pullbackPicardHom ι : S.picardGroup →+ T.picardGroup).ker =
      (restrictClass ι).ker.map eS.symm.toAddMonoidHom := by
    ext x
    simp only [AddMonoidHom.mem_ker, AddSubgroup.mem_map, AddEquiv.coe_toAddMonoidHom]
    constructor
    · intro hx
      refine ⟨eS x, ?_, eS.symm_apply_apply x⟩
      have h1 := picardToWeil_pullbackPicardHom ι x
      have h2 : picardToWeilDivisorClassGroup T (Stacks.SheafOfModules.pullbackPicardHom ι x) = 0 :=
        (congrArg (picardToWeilDivisorClassGroup T) hx).trans (map_zero _)
      exact h1.symm.trans h2
    · rintro ⟨c, hc, rfl⟩
      apply hinjT
      have h1 := picardToWeil_pullbackPicardHom ι (eS.symm c)
      have h3 : picardToWeilDivisorClassGroup S (eS.symm c) = c := eS.apply_symm_apply c
      refine h1.trans ?_
      rw [h3]
      exact hc.trans (map_zero _).symm
  rw [heq]
  obtain ⟨S0, hS0⟩ := AddSubgroup.isAddFG_iff.1 hfg
  refine AddSubgroup.isAddFG_iff.2 ⟨S0.image eS.symm.toAddMonoidHom, ?_⟩
  erw [Finset.coe_image]
  exact (AddMonoidHom.map_closure _ _).symm.trans (congrArg _ hS0)

end KLOS.Descent.Glue

end
