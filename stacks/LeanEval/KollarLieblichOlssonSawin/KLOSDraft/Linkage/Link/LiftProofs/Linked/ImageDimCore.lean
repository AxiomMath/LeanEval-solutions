module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Gen.VanishingImage
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.LiftProofs.Linked.Core
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Serre.LinkInputs

set_option maxSynthPendingDepth 3

/-!
# Image dimension of `ker (resLin ι)` for an arbitrary closed immersion (Stacks 0FD5)

Same proof as `KLOS.Gen.imageDimGE_sectionsVanishingOn`, run with the ideal sheaf `ι.ker` in place of
the reduced ideal of a closed set (the bridge through the reduced structure is not available: for a
non-reduced `T` the sections vanishing on `T_red` do not vanish on `T`).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Stacks.Ample KLOS.Gen

universe u

namespace KLOS.Link.Lift.ImDim

attribute [local instance] Stacks.SectionsVanishingOnSubscheme.isInvertible_of_isInvertibleModule

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)}

theorem mem_ker_of_ker_subscheme {T : Scheme.{u}} (ι : T ⟶ X) [IsClosedImmersion ι]
    (M : X.Modules) (s : Stacks.Bertini.globalSections k f M)
    (h : Stacks.SectionsVanishingOnSubscheme.restrictionMap k f ι.ker M s = 0) :
    s ∈ LinearMap.ker (KLOS.Link.Lift.resLin (f := f) ι M) := by
  have h2 : resSec ι.ker.subschemeι M (show Γ(M, ⊤) from s) = 0 := by
    rw [← KLOS.Serre.restrictionMap_apply_eq_resSec]; exact h
  have h3 := KLOS.Serre.resSec_comp_eq_zero ι.toImage ι.ker.subschemeι M _ h2
  rw [ι.toImage_imageι] at h3
  exact (Stacks.NonvanishingPullback.pullbackGlobalSections_eq_pullbackGlobalSection ι _ _).trans h3

theorem core [IsIntegral X] (hX : NPVar X k f)
    (hn2 : 2 ≤ topologicalKrullDim X)
    (L : X.Modules) [IsInvertibleModule X L] (hL : Scheme.Modules.IsAmple X L)
    {T : Scheme.{u}} (ι : T ⟶ X) [IsClosedImmersion ι] (hη : genericPoint X ∉ Set.range ι.base) :
    ∃ M₀ : ℕ, ∀ m : ℕ, M₀ ≤ m →
      KLOS.Bertini.ImageDimGE 2 (LinearMap.ker (KLOS.Link.Lift.resLin (f := f) ι (tensorPowModule X L m)) :
        KLOS.Bertini.LinSys f (tensorPowModule X L m)) := by
  haveI := hX.isProper
  haveI := hX.irreducible
  haveI := hX.isLocallyNoetherian
  have hL' : Stacks.Ample.IsAmple X L := (Stacks.AmpleBridge.isAmple_iff_isAmple X L).2 hL
  set I := ι.ker with hI
  obtain ⟨n₀, hn₀⟩ :=
    Stacks.SectionsVanishingOnSubscheme.exists_bound_generatesOffSupport_and_isImmersion k f I hL'
  refine ⟨n₀.toNat, fun m hm => ?_⟩
  have hn : n₀ ≤ (m : ℤ) := by have := Int.self_le_toNat n₀; omega
  obtain ⟨hgen, himm⟩ := hn₀ (m : ℤ) hn
  have hsupp : (I.support : Set X) = Set.range ι.base := (KLOS.Serre.range_eq_support_ker ι).symm
  have hη' : genericPoint X ∈ Stacks.SectionsVanishingOnSubscheme.openComplement I := by
    intro hmem
    apply hη
    rw [← hsupp]
    exact hmem
  set V := Stacks.SectionsVanishingOnSubscheme.vanishingSections k f I L (m : ℤ) with hV
  haveI : FiniteDimensional k (Stacks.Bertini.globalSections k f
      (Stacks.Ample.tensorPowModule X L (m : ℤ))) := by
    have : (Stacks.Ample.tensorPowModule X L (m : ℤ)).IsCoherent :=
      Stacks.AlgebraicGeometry.CoherenceCriteria.isCoherent_of_isInvertible X _
    have := AlgebraicGeometry.finiteDimensional_globalSectionsOverField (k := k) (f := f)
      (Stacks.Ample.tensorPowModule X L (m : ℤ))
    exact LinearEquiv.finiteDimensional
      (Stacks.Chow.BertiniChain.globalSectionsLinearEquiv k f _).symm
  haveI : Nontrivial V := by
    obtain ⟨t, ht⟩ := Stacks.StalkwiseGeneration.exists_mem_nvOpen_of_span_eq_top
      (Stacks.Ample.tensorPowModule X L (m : ℤ))
      (fun s : V => (show Γ(Stacks.Ample.tensorPowModule X L (m : ℤ), ⊤) from
        (s : Stacks.Bertini.globalSections k f (Stacks.Ample.tensorPowModule X L (m : ℤ)))))
      (genericPoint X) (hgen _ hη')
    refine ⟨⟨t, 0, fun h0 => Stacks.SectionsVanishingOnSubscheme.ne_zero_of_mem_nvOpen _ ht ?_⟩⟩
    rw [h0]; rfl
  obtain ⟨N, hN⟩ : ∃ N : ℕ, Module.finrank k V = N + 1 :=
    Nat.exists_eq_succ_of_ne_zero Module.finrank_pos.ne'
  let b := Module.finBasisOfFinrankEq k V hN
  have hgenY := Stacks.SectionsVanishingOnSubscheme.generatesStalks_restrictedBasisSection k f I
    b (hgen)
  have himmb := (himm N b).1
  rw [Stacks.SectionsVanishingOnSubscheme.toProjectiveSpaceOfVanishingSections_eq k f I b hgen]
    at himmb
  haveI := himmb
  have hφ := Stacks.ImmersionEvaluationSurjective.surjectiveOnStalks_toPolynomialModel
    (Stacks.SectionsVanishingOnSubscheme.restrictedBasisSection k f I b) hgenY
    ((Stacks.SectionsVanishingOnSubscheme.openComplement I).ι ≫ f) b
  obtain ⟨i, hi, j, g, rel, ind⟩ := imageDim_core f
    (fun a => Stacks.SectionsVanishingOnSubscheme.basisSection k f b a)
    (Stacks.SectionsVanishingOnSubscheme.openComplement I) hη' hgenY hφ 2 (by simpa using hn2)
  have hker : ∀ a, (show Stacks.Bertini.globalSections k f (tensorPowModule X L m) from
      (Stacks.SectionsVanishingOnSubscheme.basisSection k f b a)) ∈
      LinearMap.ker (KLOS.Link.Lift.resLin (f := f) ι (tensorPowModule X L m)) := by
    intro a
    exact mem_ker_of_ker_subscheme ι (tensorPowModule X L (m : ℤ)) _ (b a).2
  refine ⟨_, hker i, ?_, Stacks.ProjectiveFromSections.nvOpen
    (Stacks.Ample.tensorPowModule X L (m : ℤ))
    (Stacks.SectionsVanishingOnSubscheme.basisSection k f b i), hi,
    fun a => Stacks.SectionsVanishingOnSubscheme.basisSection k f b (j a),
    fun a => hker (j a), g, rel, ind⟩
  · intro hz
    have hz' := Eq.mp (congrArg (genericPoint X ∈ ·)
      (zeroLocus_eq_zeroSetOf' (tensorPowModule X L (m : ℤ))
        (Stacks.SectionsVanishingOnSubscheme.basisSection k f b i))) hz
    exact hz' hi

end KLOS.Link.Lift.ImDim

end
