module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.RelPicL3bGeom
public import StacksFrontier.AlgebraicGeometry.FlatBaseChangeCohomology.FieldExtension
public import StacksFrontier.AlgebraicGeometry.ProperCohomologyFinite.OverFieldProper
public import StacksFrontier.AlgebraicGeometry.EulerCharAdditivity.Basic

set_option maxSynthPendingDepth 3

/-!
# Descent of non-vanishing of `H⁰` along a field extension (for `badLocus_isConstructible`, step C)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.SheafOfModules KLOS.Neron.Spec

universe u

namespace KLOS.Neron.Spec.R2.BCD

/-- If a coherent module has a nonzero global section after a field extension, it has one before
(flat base change of `H⁰`). -/
theorem nontrivial_sections_descent {κ L : Type u} [Field κ] [Field L] [Algebra κ L]
    {F F' : Scheme.{u}} (w : F' ⟶ F) (y : F' ⟶ Spec (CommRingCat.of L))
    (q : F ⟶ Spec (CommRingCat.of κ))
    (h : IsPullback w y q (Spec.map (CommRingCat.ofHom (algebraMap κ L)))) [IsProper q]
    (M : F.Modules) [M.IsQuasicoherent]
    [((Scheme.Modules.pullback w).obj M).IsCoherent] :
    Nontrivial Γ((Scheme.Modules.pullback w).obj M, ⊤) → Nontrivial Γ(M, ⊤) := by
  intro hn
  haveI : IsProper y := MorphismProperty.of_isPullback h inferInstance
  set M' := (Scheme.Modules.pullback w).obj M
  haveI : Nontrivial (cohomologyOverField L y M' 0) :=
    (cohomologyOverFieldZeroEquivSections L y M').nontrivial
  haveI : FiniteDimensional L (cohomologyOverField L y M' 0) :=
    forall_finiteDimensional_cohomologyOverField_of_isProper L y M' inferInstance 0
  have hpos : 0 < Module.finrank L (cohomologyOverField L y M' 0) := Module.finrank_pos
  rw [finrank_cohomologyOverField_baseChange_field κ L w y q h M 0] at hpos
  haveI := Module.nontrivial_of_finrank_pos hpos
  exact (cohomologyOverFieldZeroEquivSections κ q M).symm.nontrivial

/-- **Descent of triviality along a field extension of the base point.**
If `N` becomes trivial on the fibre `X' = X ×_S Spec L` over an `L`-point `u` of `S`, it is trivial
on the fibre over the image point `s` of `u`: `N_L = 𝒪` has a nonzero section, `H⁰(N_L) = H⁰(N_s) ⊗ L`
(flat base change), so `N_s` has a nonzero section, hence is trivial
(`R2.Geom.trivial_iff_nontrivial_sections`). -/
theorem fibre_trivial_of_field_ext {X S X' : Scheme.{u}} (f : X ⟶ S)
    (hs : SmoothOfRelativeDimension 1 f) (hp : IsProjectiveMorphism f) (hc : GeomConnectedFibres f)
    (N : X.picardGroup)
    (hdeg : ∀ s : S, pullbackPicardHom (f.fiberι s) N ∈ picDegZero (f.fiberToSpecResidueField s))
    {L : Type u} [Field L] (u : Spec (CommRingCat.of L) ⟶ S) (v : X' ⟶ X)
    (y : X' ⟶ Spec (CommRingCat.of L)) (h : IsPullback v y f u)
    (hN : pullbackPicardHom v N = 0) :
    pullbackPicardHom (f.fiberι (u (IsLocalRing.closedPoint L))) N = 0 := by
  classical
  haveI : IsProper f := isProper_of_isProjectiveMorphism f hp
  -- reduce to the canonical pullback
  have hN' : pullbackPicardHom (pullback.fst f u) N = 0 := by
    have h1 : h.isoPullback.inv ≫ v = pullback.fst f u := h.isoPullback_inv_fst
    rw [← h1, pullbackPicardHom_comp_apply, hN, map_zero]
  obtain ⟨M, hM, hNM⟩ := exists_picardClass_eq X.presheaf X.ringCatIsSheaf N
  set s := u (IsLocalRing.closedPoint L) with hsdef
  refine (Geom.trivial_iff_nontrivial_sections f hs hp hc N hdeg M hM hNM.symm s).2 ?_
  let ι := Scheme.descResidueField (Scheme.stalkClosedPointTo u)
  have hu : Spec.map ι ≫ S.fromSpecResidueField s = u :=
    Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField L S u
  letI : Algebra (IsLocalRing.ResidueField ↑(S.presheaf.stalk s)) L := ι.hom.toAlgebra
  have hcond : pullback.fst f u ≫ f = (pullback.snd f u ≫ Spec.map ι) ≫ S.fromSpecResidueField s := by
    rw [Category.assoc, hu]; exact pullback.condition
  let w : pullback f u ⟶ f.fiber s := pullback.lift (pullback.fst f u) (pullback.snd f u ≫ Spec.map ι) hcond
  have hw : w ≫ f.fiberι s = pullback.fst f u := pullback.lift_fst _ _ _
  have hpb : IsPullback w (pullback.snd f u) (f.fiberToSpecResidueField s)
      (Spec.map (CommRingCat.ofHom (algebraMap (IsLocalRing.ResidueField ↑(S.presheaf.stalk s)) L))) := by
    have hout : IsPullback (w ≫ f.fiberι s) (pullback.snd f u) f
        (Spec.map ι ≫ S.fromSpecResidueField s) := by
      rw [hw, hu]; exact IsPullback.of_hasPullback f u
    exact IsPullback.of_right hout (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback f _)
  haveI := hM
  have hq : IsProper (f.fiberToSpecResidueField s : f.fiber s ⟶
      Spec (CommRingCat.of (IsLocalRing.ResidueField ↑(S.presheaf.stalk s)))) :=
    inferInstanceAs (IsProper (pullback.snd f (S.fromSpecResidueField s)))
  haveI : IsProper (pullback.snd f u) := inferInstance
  have hMinv : Stacks.SheafOfModules.IsInvertible (f.fiber s).presheaf (f.fiber s).ringCatIsSheaf
      ((Scheme.Modules.pullback (f.fiberι s)).obj M) :=
    Stacks.RingedSpace.modulePullback_isInvertible (f.fiberι s).toLRSHom.toShHom M
  have hMag : AlgebraicGeometry.SheafOfModules.IsInvertible (f.fiber s).presheaf
      (f.fiber s).ringCatSheaf.property ((Scheme.Modules.pullback (f.fiberι s)).obj M) :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).1 hMinv
  haveI := hMag
  haveI : AlgebraicGeometry.SheafOfModules.IsInvertible (f.fiber s).sheaf.obj
      (f.fiber s).ringCatSheaf.property ((Scheme.Modules.pullback (f.fiberι s)).obj M) := hMag
  haveI : ((Scheme.Modules.pullback (f.fiberι s)).obj M).IsQuasicoherent :=
    Stacks.Divisors.isQuasicoherent_of_isInvertible _
  -- sections of the pulled back module over `X'`
  have hMinv' : Stacks.SheafOfModules.IsInvertible (pullback f u).presheaf
      (pullback f u).ringCatIsSheaf ((Scheme.Modules.pullback (pullback.fst f u)).obj M) :=
    Stacks.RingedSpace.modulePullback_isInvertible (pullback.fst f u).toLRSHom.toShHom M
  have hcls : (pullback f u).picardClass ((Scheme.Modules.pullback (pullback.fst f u)).obj M) hMinv' = 0 := by
    have := Stacks.SheafOfModules.pullbackPicardHom_picardClass (pullback.fst f u) M hM
    have hNM' : X.picardClass M hM = N := hNM
    rw [hNM', hN'] at this
    exact this.symm
  rw [Scheme.picardClass_eq_zero_iff] at hcls
  obtain ⟨e1⟩ := hcls
  haveI : IsIntegral (pullback f u) := by
    haveI := hc L u
    haveI := hs
    haveI := DegConst.smoothOfRelativeDimension_snd f u
    haveI : Smooth (pullback.snd f u) := SmoothOfRelativeDimension.smooth 1 _
    exact Stacks.Chow.isIntegral_of_connectedSpace_of_smooth (pullback.snd f u)
  have hO : Nontrivial Γ(SheafOfModules.unit (pullback f u).ringCatSheaf, ⊤) :=
    (isField_of_universallyClosed L (pullback.snd f u)).nontrivial
  have hfst : Nontrivial Γ((Scheme.Modules.pullback (pullback.fst f u)).obj M, ⊤) :=
    (AlgebraicGeometry.Cube.nontrivial_sections_iff_of_iso e1).2 hO
  have e3 : Nontrivial Γ((Scheme.Modules.pullback (w ≫ f.fiberι s)).obj M, ⊤) := by
    rw [hw]; exact hfst
  have e2 := (Scheme.Modules.pullbackComp w (f.fiberι s)).app M
  have hn : Nontrivial Γ((Scheme.Modules.pullback w).obj
      ((Scheme.Modules.pullback (f.fiberι s)).obj M), ⊤) :=
    (AlgebraicGeometry.Cube.nontrivial_sections_iff_of_iso e2).2 e3
  haveI : IsLocallyNoetherian (pullback f u) := by
    haveI := hs
    haveI := DegConst.smoothOfRelativeDimension_snd f u
    haveI : Smooth (pullback.snd f u) := SmoothOfRelativeDimension.smooth 1 _
    exact LocallyOfFiniteType.isLocallyNoetherian (pullback.snd f u)
  have hinv3 : Stacks.SheafOfModules.IsInvertible (pullback f u).presheaf
      (pullback f u).ringCatIsSheaf ((Scheme.Modules.pullback w).obj
        ((Scheme.Modules.pullback (f.fiberι s)).obj M)) :=
    Stacks.RingedSpace.modulePullback_isInvertible w.toLRSHom.toShHom _
  have hag3 := (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).1 hinv3
  haveI := hag3
  haveI : AlgebraicGeometry.SheafOfModules.IsInvertible (pullback f u).sheaf.obj
      (pullback f u).ringCatSheaf.property ((Scheme.Modules.pullback w).obj
        ((Scheme.Modules.pullback (f.fiberι s)).obj M)) := hag3
  haveI : ((Scheme.Modules.pullback w).obj
      ((Scheme.Modules.pullback (f.fiberι s)).obj M)).IsCoherent :=
    Stacks.AlgebraicGeometry.CoherenceCriteria.isCoherent_of_isInvertible _ _
  exact @nontrivial_sections_descent _ L _ _ _ _ _ w (pullback.snd f u) (f.fiberToSpecResidueField s) hpb hq _ _ _ hn
