module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.Generation.FreshPair.GeomIrrImage
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Section16
public import StacksFrontier.AlgebraicGeometry.Modules.CokernelSupportNonvanishing
public import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.AmpleTwistingSheaf
public import StacksFrontier.AlgebraicGeometry.TwistPullbackRatio.Comparison
public import StacksFrontier.AlgebraicGeometry.ProjectiveFromSections.PinnedTwist
public import StacksFrontier.AlgebraicGeometry.AmplePullback.Affine
public import StacksFrontier.AlgebraicGeometry.Descent.EffectiveEpi.QuasicoherentSectionsEqualizer

set_option maxSynthPendingDepth 3

/-!
# Piece 2 of `exists_projective_model`: the hyperplane bundle on the image

For a closed immersion `ι : Y → ℙᴺ_k` through which the immersion `ν : Z → ℙᴺ` of `s` factors (via
an open immersion `φ : Z → Y`), the bundle `M = ι^* 𝒪(1)` on `Y` is ample, the coordinates
`t_i = ι^* T_i` generate it, and `φ^*(M, t)` is `(L, s)` (Stacks 01NE: `α : ν^* 𝒪(1) ≅ L`,
`α (ν^* T_i) = s_i`), so that zero loci of `∑ ℓ_i t_i` pull back to zero loci of `∑ ℓ_i s_i`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.Chow Stacks.Ample
  Stacks.ProjectiveFromSections KLOS.Bertini

universe u

namespace KLOS.FreshPair

variable {k : Type u} [Field k] {N : ℕ} {Z Y : Scheme.{u}} {L : Z.Modules}

theorem mem_zeroLocus_iff_notMem_nv (N : Y.Modules)
    [SheafOfModules.IsInvertible Y.sheaf.obj Y.ringCatSheaf.property N]
    [Stacks.Ample.IsInvertibleModule Y N] (s : Γ(N, ⊤)) (x : Y) :
    x ∈ zeroLocus N s ↔ x ∉ nonvanishingLocus N s := by
  rw [mem_nonvanishingLocus_iff_notMem_supportSet_zeroScheme, not_not]
  rfl

theorem preimage_zeroLocus_pullback_iso (φ : Z ⟶ Y) (M : Y.Modules)
    [SheafOfModules.IsInvertible Y.sheaf.obj Y.ringCatSheaf.property M]
    [Stacks.Ample.IsInvertibleModule Y M] (L : Z.Modules)
    [SheafOfModules.IsInvertible Z.sheaf.obj Z.ringCatSheaf.property L]
    [Stacks.Ample.IsInvertibleModule Z L]
    (e : (Scheme.Modules.pullback φ).obj M ≅ L) (σ : Γ(M, ⊤)) :
    φ ⁻¹' zeroLocus M σ = zeroLocus L (e.hom.app ⊤ (pullbackGlobalSections φ M σ)) := by
  haveI h0 : SheafOfModules.IsFiniteLocallyFreeOfRank ((Scheme.Modules.pullback φ).obj M) 1 :=
    AlgebraicGeometry.isFiniteLocallyFreeOfRank_pullback φ M 1
  haveI : Stacks.Ample.IsInvertibleModule Z ((Scheme.Modules.pullback φ).obj M) :=
    Stacks.InvertiblePullback.isInvertibleModule_pullback φ M
  haveI := KLOS.Bertini.S16.isInvertible_of_module ((Scheme.Modules.pullback φ).obj M)
  have hz := Stacks.Chow.SectionZeroScheme.zeroSchemeOfSection_pullback φ M 1 σ
  ext x
  rw [Set.mem_preimage, mem_zeroLocus_iff_notMem_nv (N := L), 
    Stacks.CokernelSupport.nonvanishingLocus_iso_app e, ← mem_zeroLocus_iff_notMem_nv (N := (Scheme.Modules.pullback φ).obj M)]
  show φ x ∈ (zeroSchemeOfSection Y M σ).support ↔ x ∈ (zeroSchemeOfSection Z _ _).support
  rw [hz, Scheme.IdealSheafData.support_comap]
  rfl


attribute [local instance] MvPolynomial.gradedAlgebra in
/-- Every point of `ℙᴺ_ℤ` lies in a standard chart `D₊(Tᵢ)`, so some coordinate does not vanish. -/
theorem exists_coord_nonvanishing (p : projectiveSpaceAtUniverse.{u} N) :
    ∃ i, p ∈ Stacks.Ample.nonvanishingLocus (Stacks.AmpleProjectiveImmersion.twistingSheafAtUniverse.{u} N)
      (Stacks.TwistPullbackPinned.coordGlobalSection.{u} N i) := by
  have hf : Algebra.adjoin (Stacks.SectionsToProjectiveSpace.coordGrading.{u} N 0)
      (Set.range fun i : Fin (N + 1) => (MvPolynomial.X i : Stacks.SectionsToProjectiveSpace.coordRing.{u} N)) = ⊤ := by
    have key : ∀ q : MvPolynomial (Fin (N + 1)) (ULift.{u} ℤ),
        q ∈ Algebra.adjoin (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) (ULift.{u} ℤ) 0)
          (Set.range fun i : Fin (N + 1) => (MvPolynomial.X i : MvPolynomial (Fin (N + 1)) (ULift.{u} ℤ))) := by
      intro q
      induction q using MvPolynomial.induction_on with
      | C a =>
        exact Subalgebra.algebraMap_mem _
          (⟨MvPolynomial.C a, MvPolynomial.isHomogeneous_C _ a⟩ :
            MvPolynomial.homogeneousSubmodule (Fin (N + 1)) (ULift.{u} ℤ) 0)
      | add p q hp hq => exact add_mem hp hq
      | mul_X p i hp => exact mul_mem hp (Algebra.subset_adjoin ⟨i, rfl⟩)
    exact top_le_iff.mp fun q _ => key q
  have hcov := AlgebraicGeometry.Proj.iSup_basicOpen_eq_top' (Stacks.SectionsToProjectiveSpace.coordGrading.{u} N)
    (fun i : Fin (N + 1) => (MvPolynomial.X i : Stacks.SectionsToProjectiveSpace.coordRing.{u} N))
    (fun i => ⟨1, Stacks.SectionsToProjectiveSpace.X_mem_coordGrading_one i⟩) hf
  have hp := hcov.ge (show p ∈ (⊤ : (projectiveSpaceAtUniverse.{u} N).Opens) from trivial)
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hp
  exact ⟨i, Stacks.TwistPullbackPinned.mem_nonvanishingLocus_coordGlobalSection i hi⟩

/-- **Hyperplane bundle on the image** (EXTERNAL: Stacks 01NE / 0B5T + ampleness of `𝒪(1)` on
`ℙᴺ_k` pulled back along a closed immersion). -/
theorem exists_hyperplane_bundle (f : Z ⟶ Spec (.of k))
    [SheafOfModules.IsInvertible Z.sheaf.obj Z.ringCatSheaf.property L]
    [Stacks.Ample.IsInvertibleModule Z L] (s : Fin (N + 1) → Γ(L, ⊤))
    (hs : Stacks.ProjectiveFromSections.GeneratesStalks s)
    (g : Y ⟶ Spec (.of k)) (φ : Z ⟶ Y) (ι : Y ⟶ projectiveSpaceOver N (Spec (.of k)))
    [IsOpenImmersion φ] (hφg : φ ≫ g = f) [IsClosedImmersion ι]
    (hφι : φ ≫ ι = Stacks.ProjectiveFromSections.toProjectiveSpaceOver s hs f)
    (hιg : ι ≫ (projectiveSpaceOver N (Spec (.of k)) ↘ Spec (.of k)) = g) :
    ∃ (M : Y.Modules) (_ : IsInvertibleModule Y M) (t : Fin (N + 1) → Γ(M, ⊤)),
      Scheme.Modules.IsAmple Y M ∧ (∀ y : Y, ∃ ℓ : Fin (N + 1) → k,
        y ∉ zeroLocus M (KLOS.hyperplaneSection g t ℓ)) ∧
      ∀ ℓ : Fin (N + 1) → k, φ ⁻¹' zeroLocus M (KLOS.hyperplaneSection g t ℓ) =
        (zeroScheme Z L (KLOS.hyperplaneSection f s ℓ)).support := by
  classical
  set πi := projectiveSpaceOver.toIntegralAtUniverse N (Spec (.of k)) with hπi
  set O : (projectiveSpaceAtUniverse.{u} N).Modules := Stacks.AmpleProjectiveImmersion.twistingSheafAtUniverse.{u} N with hO
  set O1 : (projectiveSpaceOver N (Spec (.of k))).Modules :=
    Stacks.AmpleProjectiveImmersion.projectiveSpaceTwistingSheaf N (Spec (.of k)) with hO1
  haveI hinvO1 : Stacks.Ample.IsInvertibleModule _ O1 :=
    Stacks.TwistPullbackPinned.isInvertibleModule_pullback_twistingSheafAtUniverse πi
  haveI hampO1 : Scheme.Modules.IsAmple _ O1 :=
    (Stacks.AmpleBridge.isAmple_iff_isAmple _ O1).1
      (Stacks.ProjectiveSpace.isAmple_projectiveSpaceTwistingSheaf N (Spec (.of k)))
  set M : Y.Modules := (Scheme.Modules.pullback ι).obj O1 with hM
  haveI hinvM : Stacks.Ample.IsInvertibleModule Y M :=
    Stacks.InvertiblePullback.isInvertibleModule_pullback ι O1
  haveI := KLOS.Bertini.S16.isInvertible_of_module M
  haveI := KLOS.Bertini.S16.isInvertible_of_module L
  set t : Fin (N + 1) → Γ(M, ⊤) := fun i =>
    pullbackGlobalSections ι O1 (Stacks.TwistPullbackPinned.pullbackCoordSection πi i) with ht
  have hamp : Scheme.Modules.IsAmple Y M := Scheme.Modules.isAmple_pullback_of_isClosedImmersion ι O1 hampO1
  have hbf : ∀ y : Y, ∃ ℓ : Fin (N + 1) → k,
      y ∉ zeroLocus M (KLOS.hyperplaneSection g t ℓ) := by
    intro y
    obtain ⟨i, hi⟩ := exists_coord_nonvanishing (πi (ι y))
    refine ⟨Pi.single i 1, ?_⟩
    have hsec : KLOS.hyperplaneSection g t (Pi.single i 1) = t i := by
      unfold KLOS.hyperplaneSection
      simp [Pi.single_apply, apply_ite]
    rw [hsec, mem_zeroLocus_iff_notMem_nv, not_not]
    have h1 := Stacks.TwistPullbackPinned.mem_nonvanishingLocus_pullbackGlobalSections πi O
      (Stacks.TwistPullbackPinned.coordGlobalSection N i) (x := ι y) hi
    exact Stacks.TwistPullbackPinned.mem_nonvanishingLocus_pullbackGlobalSections ι O1 _ h1
  have hloc : ∀ ℓ : Fin (N + 1) → k, φ ⁻¹' zeroLocus M (KLOS.hyperplaneSection g t ℓ) =
        (zeroScheme Z L (KLOS.hyperplaneSection f s ℓ)).support := by
    intro ℓ
    have hpin : ∀ i, (nvCover s i).ι ≫ ((φ ≫ ι) ≫ πi) =
        chartHom s i := by
      intro i
      rw [hφι]
      exact ι_toProjectiveSpaceOver s hs f i
    obtain ⟨α, hα, hαs⟩ := Stacks.TwistPullbackPinned.exists_iso_pullback_twistingSheafAtUniverse
      s ((φ ≫ ι) ≫ πi) (isOpenCover_nvCover_of_generatesStalks s hs) hpin
    haveI := hα
    let e : (Scheme.Modules.pullback φ).obj M ≅ L :=
      ((Scheme.Modules.pullbackComp φ ι).app O1) ≪≫ ((Scheme.Modules.pullbackComp (φ ≫ ι) πi).app O)
        ≪≫ asIso α
    have hcoord : ∀ i, e.hom.app ⊤ (pullbackGlobalSections φ M (t i)) = s i := by
      intro i
      have h1 := AlgebraicGeometry.SectionsEqualizer.pullbackGlobalSections_comp φ ι O1
        (Stacks.TwistPullbackPinned.pullbackCoordSection πi i)
      have h2 := AlgebraicGeometry.SectionsEqualizer.pullbackGlobalSections_comp (φ ≫ ι) πi O
        (Stacks.TwistPullbackPinned.coordGlobalSection N i)
      show α.app ⊤ (((Scheme.Modules.pullbackComp (φ ≫ ι) πi).hom.app O).app ⊤
        (((Scheme.Modules.pullbackComp φ ι).hom.app O1).app ⊤
          (pullbackGlobalSections φ M (t i)))) = s i
      rw [show pullbackGlobalSections φ M (t i) = pullbackGlobalSections φ _
        (pullbackGlobalSections ι O1 (Stacks.TwistPullbackPinned.pullbackCoordSection πi i)) from rfl,
        h1]
      exact (congrArg (α.app ⊤) h2).trans (hαs i)
    have key : e.hom.app ⊤ (pullbackGlobalSections φ M (KLOS.hyperplaneSection g t ℓ)) =
        KLOS.hyperplaneSection f s ℓ := by
      have hsc : ∀ i, φ.appTop (((Scheme.ΓSpecIso (.of k)).inv ≫ g.appTop) (ℓ i)) =
          ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop) (ℓ i) := by
        intro i
        rw [← hφg, Scheme.Hom.comp_appTop]
        rfl
      unfold KLOS.hyperplaneSection
      simp only [map_sum, AlgebraicGeometry.SectionsEqualizer.pullbackGlobalSections_smul,
        Scheme.Modules.Hom.app_smul, hcoord, hsc]
    rw [preimage_zeroLocus_pullback_iso φ M L e, key]
    rfl
  exact ⟨M, hinvM, t, hamp, hbf, hloc⟩

end KLOS.FreshPair

end
