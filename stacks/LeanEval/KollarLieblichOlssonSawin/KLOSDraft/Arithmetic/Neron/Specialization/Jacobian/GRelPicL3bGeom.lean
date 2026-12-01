module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.GPiecesDefs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Small.Curve
public import StacksFrontier.AlgebraicGeometry.Cube.SeesawClosed

set_option maxSynthPendingDepth 3

/-!
# Geometric leaves for `badLocus_isConstructible` (L3b-geom)

Route (docstring of `RelPicL3b.badLocus_isConstructible`):
1. `isClosed_trivialLocus` (A): for `f : X ⟶ S` smooth projective of relative dimension 1 with
   geometrically connected fibres and `N ∈ Pic X` of degree `0` on every fibre, the locus of
   `s ∈ S` with `N|_{X_s}` trivial is closed (= `{h⁰(N_s) ≥ 1}`: upper semicontinuity of `h⁰`
   for the proper flat f.p. `f`, plus: degree 0 with a nonzero section on a geometrically integral
   curve forces triviality).
2. (B) `S = 𝒥_B ×_B 𝒥_B`, `N = (pr₁,pr₂)^*(PB ⊗ PB⁻¹)` on `T_S`; `N` has degree 0 on every fibre
   (local constancy of degree on the flat proper `T_S → S`, `S` connected over each component of
   `Spec B`, `PoincareData.generic`).
3. (C) `badLocus P = image of (Z ∖ Δ)` under `S → Spec B`, `Z` the trivial locus of `N`
   (descent of triviality along field extensions, using the section `σ`).
4. (D) Chevalley (`Scheme.Hom.isConstructible_image`) + `Z ∖ Δ` constructible.

Route for (A) (this file; fully proved). `isClosed_trivialLocus` carries `[IsLocallyNoetherian S]`
(statement change approved by the lead):
* `trivial_iff_nontrivial_sections`: the fibre `X_s` is smooth, geometrically connected, projective
  (`fibre_hyps`), hence an integral proper curve; degree 0 plus a nonzero section gives triviality
  (`isTrivial_of_invertibleCurveDegree_nonpos`); conversely `𝒪` has a nonzero section.
* `isClosed_nontrivial_sections`: closedness is local; for an affine open `Spec R ↪ S`
  (`R` Noetherian) `isClosed_preimage_nontrivial_sections` applies
  `Cube.isClosed_setOf_nontrivial_sections_fiber_of_isInvertible` to `X ×_S Spec R → Spec R`,
  transporting fibres by `nontrivial_fibre_iff_of_isPullback` / `nontrivial_pullback_iff_of_iso`
  (pullback of modules along isomorphic fibres does not change nonvanishing of `Γ`).
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.SheafOfModules KLOS.Neron.Spec
  TopologicalSpace

universe u

namespace KLOS.Neron.Spec.G.R2.Geom

/-- The fibre `X_s → Spec κ(s)` is smooth projective of relative dimension 1 with geometrically
connected fibres. -/
theorem fibre_hyps {X S : Scheme.{u}} (f : X ⟶ S)
    (hs : SmoothOfRelativeDimension 1 f) (hp : IsProjectiveMorphism f)
    (hc : GeomConnectedFibres f) (s : S) :
    SmoothOfRelativeDimension 1 (f.fiberToSpecResidueField s) ∧
      IsProjectiveMorphism (f.fiberToSpecResidueField s) ∧
      GeomConnectedFibres (f.fiberToSpecResidueField s) := by
  have := smoothOfRelativeDimension_isStableUnderBaseChange 1
  have P1 := IsPullback.of_hasPullback f (S.fromSpecResidueField s)
  refine ⟨MorphismProperty.of_isPullback (P := @SmoothOfRelativeDimension 1) P1 hs,
    IsProjectiveMorphism.baseChange hp _, ?_⟩
  intro L' _ y
  have P2 := IsPullback.of_hasPullback (f.fiberToSpecResidueField s) y
  have P3 : IsPullback (pullback.fst (f.fiberToSpecResidueField s) y ≫ f.fiberι s)
      (pullback.snd (f.fiberToSpecResidueField s) y) f (y ≫ S.fromSpecResidueField s) :=
    P2.paste_horiz P1
  have h := hc L' (y ≫ S.fromSpecResidueField s)
  have e := P3.isoPullback
  exact (e.hom.homeomorph.symm.surjective).connectedSpace e.hom.homeomorph.symm.continuous

/-- Fibrewise: `N_s` is trivial iff `N_s` has a nonzero global section (degree `0`, geometrically
integral proper curve fibre; `isTrivial_of_invertibleCurveDegree_nonpos`). -/
theorem trivial_iff_nontrivial_sections {X S : Scheme.{u}} (f : X ⟶ S)
    (hs : SmoothOfRelativeDimension 1 f) (hp : IsProjectiveMorphism f)
    (hc : GeomConnectedFibres f) (N : X.picardGroup)
    (hdeg : ∀ s : S, pullbackPicardHom (f.fiberι s) N ∈ picDegZero (f.fiberToSpecResidueField s))
    (L : X.Modules) (hL : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatIsSheaf L)
    (hN : N = X.picardClass L hL) (s : S) :
    pullbackPicardHom (f.fiberι s) N = 0 ↔
      Nontrivial Γ((Scheme.Modules.pullback (f.fiberι s)).obj L, ⊤) := by
  obtain ⟨h1, h2, h3⟩ := fibre_hyps f hs hp hc s
  obtain ⟨hcurve, hproper, hsm, hirr, -⟩ :=
    KLOS.MordellWeil.Small.curve_instances' _ _ (f.fiberToSpecResidueField s) h1 h2 h3
  have hconn : ConnectedSpace (f.fiber s) := by
    have h := h3 (S.residueField s) (𝟙 _)
    have e := asIso (pullback.fst (f.fiberToSpecResidueField s) (𝟙 (Spec (S.residueField s))))
    exact (e.hom.homeomorph.surjective).connectedSpace e.hom.homeomorph.continuous
  have hint : IsIntegral (f.fiber s) :=
    Stacks.Chow.isIntegral_of_connectedSpace_of_smooth (f.fiberToSpecResidueField s)
  have hdim : topologicalKrullDim (f.fiber s) ≤ 1 := hcurve.topologicalKrullDim_eq_one.le
  set M := (Scheme.Modules.pullback (f.fiberι s)).obj L with hMdef
  have hMinv : Stacks.SheafOfModules.IsInvertible (f.fiber s).presheaf
      (f.fiber s).ringCatIsSheaf M :=
    Stacks.RingedSpace.modulePullback_isInvertible (f.fiberι s).toLRSHom.toShHom L
  have hM : pullbackPicardHom (f.fiberι s) N = (f.fiber s).picardClass M hMinv := by
    rw [hN]
    exact Stacks.SheafOfModules.pullbackPicardHom_picardClass (f.fiberι s) L hL
  have hMag : AlgebraicGeometry.SheafOfModules.IsInvertible (f.fiber s).presheaf
      (f.fiber s).ringCatSheaf.property M :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ M).1 hMinv
  have hd := hdeg s
  rw [hM] at hd ⊢
  have hd0 : @AlgebraicGeometry.invertibleCurveDegree _ _ (f.fiber s)
      (f.fiberToSpecResidueField s) hproper hdim M hMag = 0 := by
    unfold picDegZero at hd
    simp only [AddSubgroup.mem_iInf] at hd
    have := hd hproper hdim
    rw [AddMonoidHom.mem_ker] at this
    have e := Stacks.Picard.ofSchemeDegree_picardClass (IsLocalRing.ResidueField (S.presheaf.stalk s))
      (f.fiberToSpecResidueField s) hdim M hMinv
    exact e.symm.trans this
  rw [Scheme.picardClass_eq_zero_iff]
  haveI := hint
  haveI := hproper
  have hUC : UniversallyClosed (f.fiberToSpecResidueField s : f.fiber s ⟶
      Spec (.of (IsLocalRing.ResidueField (S.presheaf.stalk s)))) := hproper.toUniversallyClosed
  haveI := hMag
  haveI : AlgebraicGeometry.SheafOfModules.IsInvertible (f.fiber s).sheaf.obj
      (f.fiber s).ringCatSheaf.property M := hMag
  constructor
  · intro h
    obtain ⟨e⟩ := h
    exact ((@AlgebraicGeometry.Cube.nonempty_iso_unit_iff_nontrivial_sections _ _ _
      (f.fiberToSpecResidueField s) hint hUC M hMag).1 ⟨e⟩).1
  · intro h
    obtain ⟨t, ht⟩ := exists_ne (0 : Γ(M, ⊤))
    exact AlgebraicGeometry.isTrivial_of_invertibleCurveDegree_nonpos _
      (f.fiberToSpecResidueField s) hdim M (Stacks.PresheafOfModules.sectionOfTop M.val t)
      (fun h' => ht ((Stacks.PresheafOfModules.sectionOfTop_val_top M.val t).symm.trans h'))
      hd0.le

theorem nontrivial_sections_pullback_iso {T1 T2 : Scheme.{u}} (e : T1 ≅ T2) (N : T2.Modules) :
    Nontrivial Γ((Scheme.Modules.pullback e.hom).obj N, ⊤) ↔ Nontrivial Γ(N, ⊤) := by
  haveI := isEquivalence_modulesPullback_of_iso e
  haveI hfin : (Opens.map e.hom.base).Final := by
    have h : Opens.map e.hom.base = (Opens.mapMapIso (asIso e.hom.base)).functor := rfl
    rw [h]; infer_instance
  haveI : IsOpenImmersion e.hom := IsOpenImmersion.of_isIso e.hom
  haveI hiso : IsIso (SheafOfModules.pullbackObjUnitToUnit
      (AlgebraicGeometry.Scheme.Hom.toRingCatSheafHom e.hom)) := inferInstance
  let F := Scheme.Modules.pullback e.hom
  have u : F.obj (SheafOfModules.unit T2.ringCatSheaf) ≅ SheafOfModules.unit T1.ringCatSheaf :=
    @asIso _ _ _ _ _ hiso
  have E1 : (SheafOfModules.unit T1.ringCatSheaf ⟶ F.obj N) ≃
      (SheafOfModules.unit T2.ringCatSheaf ⟶ N) :=
    (u.homCongr (Iso.refl _)).symm.trans (Functor.FullyFaithful.ofFullyFaithful F).homEquiv.symm
  have E2 : Γ(F.obj N, ⊤) ≃ (SheafOfModules.unit T1.ringCatSheaf ⟶ F.obj N) :=
    (Stacks.SheafOfModules.FiniteTypeKernel.sectionsEquivOfTerminal (F.obj N)
      (Limits.isTerminalTop (α := T1.Opens))).symm.trans (F.obj N).unitHomEquiv.symm
  have E3 : Γ(N, ⊤) ≃ (SheafOfModules.unit T2.ringCatSheaf ⟶ N) :=
    (Stacks.SheafOfModules.FiniteTypeKernel.sectionsEquivOfTerminal N
      (Limits.isTerminalTop (α := T2.Opens))).symm.trans N.unitHomEquiv.symm
  exact (E2.trans (E1.trans E3.symm)).nontrivial_congr
theorem nontrivial_pullback_iff_of_iso {X T1 T2 : Scheme.{u}} (h1 : T1 ⟶ X) (h2 : T2 ⟶ X)
    (e : T1 ≅ T2) (he : e.hom ≫ h2 = h1) (L : X.Modules) :
    Nontrivial Γ((Scheme.Modules.pullback h1).obj L, ⊤) ↔
      Nontrivial Γ((Scheme.Modules.pullback h2).obj L, ⊤) := by
  subst he
  rw [← nontrivial_sections_pullback_iso e ((Scheme.Modules.pullback h2).obj L)]
  exact (AlgebraicGeometry.Cube.nontrivial_sections_iff_of_iso
    ((Scheme.Modules.pullbackComp e.hom h2).app L)).symm
theorem nontrivial_fibre_iff_of_isPullback {P X Y Z : Scheme.{u}} {fst : P ⟶ X} {snd : P ⟶ Y}
    {f : X ⟶ Z} {g : Y ⟶ Z} [IsOpenImmersion g] (h : IsPullback fst snd f g) (y : Y)
    (L : X.Modules) :
    Nontrivial Γ((Scheme.Modules.pullback (snd.fiberι y ≫ fst)).obj L, ⊤) ↔
      Nontrivial Γ((Scheme.Modules.pullback (f.fiberι (g y))).obj L, ⊤) := by
  have hsq := isPullback_fiberToSpecResidueField_of_isPullback h y
  haveI : IsIso (g.residueFieldMap y) :=
    Scheme.instIsIsoCommRingCatResidueFieldMapOfIsOpenImmersion g y
  haveI : IsIso (Spec.map (g.residueFieldMap y)) :=
    ⟨Spec.map (inv (g.residueFieldMap y)),
      by rw [← Spec.map_comp, IsIso.inv_hom_id, Spec.map_id],
      by rw [← Spec.map_comp, IsIso.hom_inv_id, Spec.map_id]⟩
  haveI := hsq.isIso_fst_of_isIso
  refine nontrivial_pullback_iff_of_iso _ _ (asIso (pullback.map snd (Y.fromSpecResidueField y) f
    (Z.fromSpecResidueField (g y)) fst (Spec.map (g.residueFieldMap y)) g h.w.symm
    (Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField g y).symm)) ?_ L
  exact pullback.lift_fst _ _ _

theorem nontrivial_pullback_iff_of_base_iso {X P Y W W' : Scheme.{u}} (q : P ⟶ Y) (w : W ⟶ Y)
    (w' : W' ⟶ Y) (r : W' ⟶ W) [IsIso r] (h : r ≫ w = w') (m : P ⟶ X) (L : X.Modules) :
    Nontrivial Γ((Scheme.Modules.pullback (pullback.fst q w ≫ m)).obj L, ⊤) ↔
      Nontrivial Γ((Scheme.Modules.pullback (pullback.fst q w' ≫ m)).obj L, ⊤) := by
  subst h
  refine nontrivial_pullback_iff_of_iso _ _ (asIso (pullback.map q (r ≫ w) q w (𝟙 P) r (𝟙 Y)
    (by simp) (by simp))).symm ?_ L
  simp

/-- Over an affine open `Spec R ↪ S` with `R` Noetherian the `h⁰ ≥ 1` locus is closed. -/
theorem isClosed_preimage_nontrivial_sections {X S : Scheme.{u}} (f : X ⟶ S)
    (hs : SmoothOfRelativeDimension 1 f) (hp : IsProjectiveMorphism f)
    (L : X.Modules) (hL : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatIsSheaf L)
    {R : Type u} [CommRing R] [IsNoetherianRing R] (j : Spec (.of R) ⟶ S) [IsOpenImmersion j] :
    IsClosed (j ⁻¹' {s : S | Nontrivial Γ((Scheme.Modules.pullback (f.fiberι s)).obj L, ⊤)}) := by
  have hsq := IsPullback.of_hasPullback f j
  haveI : IsProper f := isProper_of_isProjectiveMorphism f hp
  haveI : Smooth f := SmoothOfRelativeDimension.smooth 1 f
  haveI : Flat f := inferInstance
  haveI : IsProper (pullback.snd f j) := inferInstance
  haveI : Flat (pullback.snd f j) := inferInstance
  have hL' := Stacks.SheafOfModules.IsInvertible.toAlgebraicGeometry _ _ _ hL
  have hcl := AlgebraicGeometry.Cube.isClosed_setOf_nontrivial_sections_fiber_of_isInvertible
    (pullback.snd f j) ((Scheme.Modules.pullback (pullback.fst f j)).obj L)
  have key : j ⁻¹' {s : S | Nontrivial Γ((Scheme.Modules.pullback (f.fiberι s)).obj L, ⊤)} =
      {𝔭 : PrimeSpectrum R | Nontrivial Γ((Scheme.Modules.pullback (pullback.fst
        (pullback.snd f j)
        (Spec.map (CommRingCat.ofHom (algebraMap R 𝔭.asIdeal.ResidueField))))).obj
          ((Scheme.Modules.pullback (pullback.fst f j)).obj L), ⊤)} := by
    refine Set.ext fun (𝔭 : PrimeSpectrum R) => ?_
    show Nontrivial Γ((Scheme.Modules.pullback (f.fiberι (j 𝔭))).obj L, ⊤) ↔ _
    show _ ↔ Nontrivial Γ((Scheme.Modules.pullback (pullback.fst (pullback.snd f j)
        (Spec.map (CommRingCat.ofHom (algebraMap R 𝔭.asIdeal.ResidueField))))).obj
          ((Scheme.Modules.pullback (pullback.fst f j)).obj L), ⊤)
    rw [← nontrivial_fibre_iff_of_isPullback hsq 𝔭 L]
    refine Iff.trans ?_ (Cube.nontrivial_sections_iff_of_iso ((Scheme.Modules.pullbackComp
      (pullback.fst (pullback.snd f j)
        (Spec.map (CommRingCat.ofHom (algebraMap R 𝔭.asIdeal.ResidueField))))
      (pullback.fst f j)).app L)).symm
    have hr := Scheme.Spec.map_residueFieldIso_inv_eq_fromSpecResidueField (CommRingCat.of R) 𝔭
    haveI : IsIso (Spec.map (Scheme.Spec.residueFieldIso (CommRingCat.of R) 𝔭).inv) :=
      inferInstance
    exact (nontrivial_pullback_iff_of_base_iso (pullback.snd f j) _ _ _ hr
      (pullback.fst f j) L).symm
  rw [key]
  exact hcl

/-- Upper semicontinuity of `h⁰` for the proper flat `f` over a locally Noetherian base
(`Cube.isClosed_setOf_nontrivial_sections_fiber_of_isInvertible` after reducing to affine opens). -/
theorem isClosed_nontrivial_sections {X S : Scheme.{u}} [IsLocallyNoetherian S] (f : X ⟶ S)
    (hs : SmoothOfRelativeDimension 1 f) (hp : IsProjectiveMorphism f)
    (L : X.Modules) (hL : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatIsSheaf L) :
    IsClosed {s : S | Nontrivial Γ((Scheme.Modules.pullback (f.fiberι s)).obj L, ⊤)} := by
  set Z := {s : S | Nontrivial Γ((Scheme.Modules.pullback (f.fiberι s)).obj L, ⊤)} with hZ
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro x hx
  obtain ⟨W, hV, hxV, -⟩ := exists_isAffineOpen_mem_and_subset (x := x) (U := ⊤) trivial
  haveI : IsNoetherianRing Γ(S, W) := IsLocallyNoetherian.component_noetherian ⟨W, hV⟩
  have hcl := isClosed_preimage_nontrivial_sections f hs hp L hL (R := Γ(S, W)) hV.fromSpec
  obtain ⟨y, hy⟩ : x ∈ Set.range hV.fromSpec := by rw [hV.range_fromSpec]; exact hxV
  refine ⟨hV.fromSpec '' (hV.fromSpec ⁻¹' Z)ᶜ, ?_, ?_, ⟨y, ?_, hy⟩⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact hz
  · exact hV.fromSpec.isOpenEmbedding.isOpenMap _ hcl.isOpen_compl
  · show hV.fromSpec y ∉ Z
    rw [hy]; exact hx

/-- **(A) The trivial locus is closed.** -/
theorem isClosed_trivialLocus {X S : Scheme.{u}} [IsLocallyNoetherian S] (f : X ⟶ S)
    (hs : SmoothOfRelativeDimension 1 f) (hp : IsProjectiveMorphism f)
    (hc : GeomConnectedFibres f) (N : X.picardGroup)
    (hdeg : ∀ s : S, pullbackPicardHom (f.fiberι s) N ∈ picDegZero (f.fiberToSpecResidueField s)) :
    IsClosed {s : S | pullbackPicardHom (f.fiberι s) N = 0} := by
  obtain ⟨L, hL, hN⟩ := exists_picardClass_eq X.presheaf X.ringCatIsSheaf N
  have : {s : S | pullbackPicardHom (f.fiberι s) N = 0} =
      {s : S | Nontrivial Γ((Scheme.Modules.pullback (f.fiberι s)).obj L, ⊤)} := by
    ext s
    exact trivial_iff_nontrivial_sections f hs hp hc N hdeg L hL hN.symm s
  rw [this]
  exact isClosed_nontrivial_sections f hs hp L hL

end KLOS.Neron.Spec.G.R2.Geom

end
