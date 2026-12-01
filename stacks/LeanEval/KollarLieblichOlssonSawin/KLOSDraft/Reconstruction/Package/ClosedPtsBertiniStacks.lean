module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Reduced
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Reconstruction.ClosedPts.Zariski
public import StacksFrontier.AlgebraicGeometry.VanishingSystemImmersion.Basic

set_option maxSynthPendingDepth 3

/-!
# Bertini on `X ∖ Z` for the linear system `V_n` of Stacks 0FD5

For `X` proper and geometrically reduced over an infinite field `κ`, `L` ample invertible and `I` an
ideal sheaf, for `n ≫ 0` the members `v ∈ V_n` (sections vanishing on `V(I)`) whose zero scheme on
`X ∖ V(I)` is geometrically reduced contain a nonempty Zariski-open subset of `V_n`
(`KLOS.bertini_geometricallyReduced` applied to the immersion `X ∖ V(I) → ℙ(V_n)` of 0FD5).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Stacks.SectionsVanishingOnSubscheme Stacks.Ample
open scoped Stacks.ModuleStalk Stacks.FinGenFromCover

universe u

namespace KLOS

open CategoryTheory.Limits

attribute [local instance] Stacks.SheafOfModules.monoidalCategoryPresheafOfModules
  Stacks.SheafOfModules.symmetricCategoryPresheafOfModules
  Stacks.SheafInternalHom.isMonoidal_localIso
  Stacks.SheafInternalHom.isLocalization_sheafify Stacks.SheafInternalHom.monoidalCategory
  Stacks.SheafInternalHom.sheafifyMonoidal Stacks.SheafInternalHom.braidedCategory
  Stacks.SheafInternalHom.schemeMonoidalCategory
  Stacks.SectionRingGeometric.schemeBraidedCategory
  Stacks.SectionRingGeometric.schemePreadditive
  Stacks.SectionRingGeometric.schemeTensorRightAdditive

instance restrictedPow_isInvertibleModule {X : Scheme.{u}} (I : X.IdealSheafData) (L : X.Modules)
    [IsInvertibleModule X L] (n : ℤ) :
    IsInvertibleModule (openComplement I).toScheme (restrictedPow I (L := L) (m := n)) :=
  haveI := isInvertibleModule_tensorPowModule X L n
  Stacks.InvertiblePullback.isInvertibleModule_pullback (openComplement I).ι (tensorPowModule X L n)

open CategoryTheory.Limits in
theorem geometricallyReduced_comp_isOpenImmersion {A X S : Scheme.{u}} (g : X ⟶ S)
    [GeometricallyReduced g] (i : A ⟶ X) [IsOpenImmersion i] : GeometricallyReduced (i ≫ g) := by
  refine ⟨fun K _ y Z fst snd hpb => ?_⟩
  have hW : AlgebraicGeometry.IsReduced (pullback g y) :=
    (geometrically_iff_of_isClosedUnderIsomorphisms.mp
      (GeometricallyReduced.geometrically_isReduced (f := g))) K y
  have hw : fst ≫ i ≫ g = snd ≫ y := hpb.w
  set j : Z ⟶ pullback g y := pullback.lift (fst ≫ i) snd (by simpa using hw) with hj
  have hjs : j ≫ pullback.snd g y = snd := pullback.lift_snd _ _ _
  have hjf : j ≫ pullback.fst g y = fst ≫ i := pullback.lift_fst _ _ _
  have h1 : IsPullback fst j i (pullback.fst g y) := by
    refine IsPullback.of_bot (v₂₁ := pullback.snd g y) (v₂₂ := g) (h₃₁ := y) ?_ hjf.symm
      (IsPullback.of_hasPullback g y)
    rw [hjs]; exact hpb
  have : IsOpenImmersion j := MorphismProperty.of_isPullback h1 ‹IsOpenImmersion i›
  exact isReduced_of_isOpenImmersion j


theorem quasiCompact_comp_of_isProper {κ : Type u} [Field κ] {X : Scheme.{u}}
    (g : X ⟶ Spec (.of κ)) [IsProper g] {A : Scheme.{u}} (i : A ⟶ X)
    [IsOpenImmersion i] : QuasiCompact (i ≫ g) := by
  haveI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian g
  haveI : CompactSpace X :=
    ⟨by simpa using QuasiCompact.isCompact_preimage (f := g) Set.univ isOpen_univ isCompact_univ⟩
  haveI : IsNoetherian X := {}
  haveI : TopologicalSpace.NoetherianSpace X := inferInstance
  haveI : TopologicalSpace.NoetherianSpace A :=
    i.isOpenEmbedding.isEmbedding.isInducing.noetherianSpace
  haveI : QuasiCompact i := inferInstance
  infer_instance

theorem exists_open_geometricallyReduced_offSupport (κ : Type u) [Field κ] [Infinite κ]
    {X : Scheme.{u}} (g : X ⟶ Spec (.of κ)) [IsProper g] [GeometricallyReduced g]
    (I : X.IdealSheafData) (L : X.Modules) [IsInvertibleModule X L] (hL : IsAmple X L) :
    ∃ n₀ : ℤ, ∀ n : ℤ, n₀ ≤ n → ∀ {N : ℕ}
      (b : Module.Basis (Fin (N + 1)) κ (vanishingSections κ g I L n)),
      ∃ U : Set (vanishingSections κ g I L n), IsZariskiOpen (k := κ) U ∧ U.Nonempty ∧
        ∀ v ∈ U, v ≠ 0 ∧
          GeometricallyReduced ((zeroScheme (openComplement I).toScheme
            (restrictedPow I (L := L) (m := n)) (restrictSection I (vanishingFamily κ g I L n v))).subschemeι ≫
              (openComplement I).ι ≫ g) := by
  obtain ⟨n₀, hn₀⟩ := exists_bound_generatesOffSupport_and_isImmersion κ g I hL
  refine ⟨n₀, fun n hn N b => ?_⟩
  obtain ⟨h, himm⟩ := hn₀ n hn
  have hi := (himm N b).1
  rw [toProjectiveSpaceOfVanishingSections_eq,
    AlgebraicGeometry.isImmersion_toProjectiveSpaceOfModule_iff] at hi
  classical
  haveI : LocallyOfFiniteType ((openComplement I).ι ≫ g) := inferInstance
  haveI : QuasiCompact ((openComplement I).ι ≫ g) := quasiCompact_comp_of_isProper g _
  haveI : GeometricallyReduced ((openComplement I).ι ≫ g) :=
    geometricallyReduced_comp_isOpenImmersion g _
  haveI := hi
  obtain ⟨U, hU, hUne, hUp⟩ := bertini_geometricallyReduced ((openComplement I).ι ≫ g)
    (restrictedBasisSection κ g I b) (generatesStalks_restrictedBasisSection κ g I b h)
  refine ⟨b.equivFun.symm '' U, IsZariskiOpen.image_linearEquiv _ hU, hUne.image _, ?_⟩
  rintro _ ⟨ℓ, hℓ, rfl⟩
  obtain ⟨hℓ0, hred, -⟩ := hUp ℓ hℓ
  refine ⟨fun h => hℓ0 ?_, ?_⟩
  · have := congrArg b.equivFun h
    rwa [LinearEquiv.apply_symm_apply, map_zero] at this
  · have hsec : restrictSection I (vanishingFamily κ g I L n (b.equivFun.symm ℓ)) =
        hyperplaneSection ((openComplement I).ι ≫ g) (restrictedBasisSection κ g I b) ℓ := by
      rw [restrictSection_vanishingFamily_eq_sum_repr b]
      refine Finset.sum_congr rfl fun l _ => ?_
      have hl : b.repr (b.equivFun.symm ℓ) l = ℓ l := by
        rw [← Module.Basis.equivFun_apply, LinearEquiv.apply_symm_apply]
      rw [hl]
      rfl
    rw [hsec]
    exact hred

end KLOS

end
