module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Step.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Step.ImageDim
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Gen.Tpow
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Gen.VanishingImage

set_option maxSynthPendingDepth 3

/-!
# `ImageDimGE 2` for the restricted system `V_Y` (uniform in `D`)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Stacks.Chow Stacks.Ample
  Stacks.SectionsVanishingOnSubscheme KLOS.Bertini CategoryTheory.Limits
  Stacks.ProjectiveFromSections Stacks.ProjectiveSpaceChartRatio

universe u

namespace KLOS.Bertini.Step

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
  (L : X.Modules) [IsInvertibleModule X L]

/-- The generic point of `Y = D_red` maps outside `closure P`. -/
theorem genericPoint_Yof_notMem (P : Set X) (hPc : ∀ x ∈ P, IsClosed {x}) (hPf : P.Finite)
    (D : X.IdealSheafData) (hirr : IsIrreducible (D.support : Set X))
    (hdim : (2 : WithBot ℕ∞) ≤ topologicalKrullDim (D.support : Set X)) :
    haveI := StacksTag09NX.isIntegral_subscheme_vanishingIdeal_of_isIrreducible _ hirr
    (ιY D).base (genericPoint (Yof D)) ∉ closure P := by
  haveI := StacksTag09NX.isIntegral_subscheme_vanishingIdeal_of_isIrreducible _ hirr
  have hcl : IsClosed P := by
    have : P = ⋃ x ∈ P, ({x} : Set X) := by simp
    rw [this]
    exact hPf.isClosed_biUnion fun x hx => hPc x hx
  rw [hcl.closure_eq]
  intro hx
  set x : X := (ιY D).base (genericPoint (Yof D)) with hxdef
  have hsub : (D.support : Set X) ⊆ {x} := by
    have hr : Set.range (ιY D).base = (D.support : Set X) := by
      simpa using Scheme.IdealSheafData.range_subschemeι_vanishingIdeal D.support
    rw [← hr]
    rintro _ ⟨y, rfl⟩
    have hy : y ∈ closure ({genericPoint (Yof D)} : Set (Yof D)) := by
      rw [(genericPoint_spec (Yof D)).def]; trivial
    have h2 : (ιY D).base y ∈ closure ({x} : Set X) :=
      specializes_iff_mem_closure.1
        ((specializes_iff_mem_closure.2 hy).map (ιY D).base.hom.continuous)
    exact (hPc x hx).closure_eq ▸ h2
  have h0 : topologicalKrullDim (D.support : Set X) ≤ 0 := by
    refine (topologicalKrullDim_le_of_subset hsub).trans ?_
    exact topologicalKrullDim_zero_of_discreteTopology _
  have := hdim.trans h0
  norm_num at this


attribute [local instance] Stacks.SectionsVanishingOnSubscheme.isInvertible_of_isInvertibleModule

theorem imageDimGE_VY' [IsProper f] (P : Set X) (hPf : P.Finite) (hPc : ∀ x ∈ P, IsClosed {x})
    (m : ℤ)
    (h : GeneratesOffSupport k f
      (Scheme.IdealSheafData.vanishingIdeal ⟨closure P, isClosed_closure⟩) L m)
    (himm : ∀ (N : ℕ) (b : Module.Basis (Fin (N + 1)) k (vanishingSections k f
        (Scheme.IdealSheafData.vanishingIdeal ⟨closure P, isClosed_closure⟩) L m)),
      IsImmersion (toProjectiveSpaceOfVanishingSections k f b h))
    [FiniteDimensional k (VS f L P m)] (D : X.IdealSheafData)
    (hirr : IsIrreducible (D.support : Set X))
    (hdim : (2 : WithBot ℕ∞) ≤ topologicalKrullDim (D.support : Set X)) :
    haveI := StacksTag09NX.isIntegral_subscheme_vanishingIdeal_of_isIrreducible _ hirr
    ImageDimGE 2 (VY f L D P m) := by
  haveI := StacksTag09NX.isIntegral_subscheme_vanishingIdeal_of_isIrreducible _ hirr
  set I := Scheme.IdealSheafData.vanishingIdeal (⟨closure P, isClosed_closure⟩ : TopologicalSpace.Closeds X)
    with hI
  have hηP := genericPoint_Yof_notMem P hPc hPf D hirr hdim
  have hη' : (ιY D).base (genericPoint (Yof D)) ∈ openComplement I := by
    intro hmem
    apply hηP
    have : (I.support : Set X) = closure P :=
      Scheme.IdealSheafData.coe_support_vanishingIdeal ⟨closure P, isClosed_closure⟩
    rw [← this]; exact hmem
  set V := vanishingSections k f I L m with hV
  haveI : Nontrivial V := by
    obtain ⟨t, ht⟩ := Stacks.StalkwiseGeneration.exists_mem_nvOpen_of_span_eq_top
      (Stacks.Ample.tensorPowModule X L m)
      (fun s : V => (show Γ(Stacks.Ample.tensorPowModule X L m, ⊤) from
        (s : Stacks.Bertini.globalSections k f (Stacks.Ample.tensorPowModule X L m))))
      ((ιY D).base (genericPoint (Yof D))) (h _ hη')
    refine ⟨⟨t, 0, fun h0 => Stacks.SectionsVanishingOnSubscheme.ne_zero_of_mem_nvOpen _ ht ?_⟩⟩
    rw [h0]; rfl
  obtain ⟨N, hN⟩ : ∃ N : ℕ, Module.finrank k V = N + 1 :=
    Nat.exists_eq_succ_of_ne_zero Module.finrank_pos.ne'
  let b := Module.finBasisOfFinrankEq k V hN
  have hgenY := Stacks.SectionsVanishingOnSubscheme.generatesStalks_restrictedBasisSection k f I
    b h
  have himmb := himm N b
  rw [Stacks.SectionsVanishingOnSubscheme.toProjectiveSpaceOfVanishingSections_eq k f I b h]
    at himmb
  haveI := himmb
  have hφ := Stacks.ImmersionEvaluationSurjective.surjectiveOnStalks_toPolynomialModel
    (Stacks.SectionsVanishingOnSubscheme.restrictedBasisSection k f I b) hgenY
    ((Stacks.SectionsVanishingOnSubscheme.openComplement I).ι ≫ f) b
  haveI : LocallyOfFiniteType (gY f D) := inferInstance
  have hdimY : (2 : WithBot ℕ∞) ≤ topologicalKrullDim (Yof D) := by
    rw [Tuple.topologicalKrullDim_support_subscheme]
    have : (Dred D).support = D.support := by
      ext1
      exact Scheme.IdealSheafData.coe_support_vanishingIdeal D.support
    rw [this]; exact hdim
  obtain ⟨i, hi, j, hind⟩ := imageDim_core_closed f (ιY D)
    (fun a => Stacks.SectionsVanishingOnSubscheme.basisSection k f b a)
    (openComplement I) hη' hgenY hφ 2 hdimY
  letI := KLOS.functionFieldAlgebra (gY f D)
  let c : Fin (N + 1) → Stacks.Bertini.globalSections k (gY f D) (LY L D m) :=
    fun a => resY f L D P m ⟨(b a).1, (b a).2⟩
  have hcV : ∀ a, c a ∈ VY f L D P m := fun a => ⟨_, rfl⟩
  have hc : ∀ a, (c a : Γ(LY L D m, ⊤)) =
      pullbackGlobalSections (ιY D) (tensorPowModule X L m)
        (Stacks.SectionsVanishingOnSubscheme.basisSection k f b a) := fun a => rfl
  haveI : IsInvertibleModule X (tensorPowModule X L m) := isInvertibleModule_tensorPowModule X L m
  refine ⟨c i, hcV i, ?_, (ιY D) ⁻¹ᵁ nvOpen (tensorPowModule X L m)
      (Stacks.SectionsVanishingOnSubscheme.basisSection k f b i), hi,
    fun a => c (j a), fun a => hcV (j a),
    fun a => (ιY D).appLE (nvOpen (tensorPowModule X L m)
      (Stacks.SectionsVanishingOnSubscheme.basisSection k f b i)) _ le_rfl
      (ratio (Stacks.SectionsVanishingOnSubscheme.basisSection k f b) i (j a)), ?_, hind⟩
  · haveI : SheafOfModules.IsInvertible (Yof D).presheaf (Yof D).ringCatSheaf.2 (LY L D m) :=
      inferInstanceAs (IsInvertibleModule (Yof D) (LY L D m))
    intro hz
    have hz' := Eq.mp (congrArg (genericPoint (Yof D) ∈ ·)
      (KLOS.Gen.zeroLocus_eq_zeroSetOf' (LY L D m) (c i : Γ(LY L D m, ⊤)))) hz
    apply hz'
    show genericPoint (Yof D) ∈ Stacks.Ample.nonvanishingLocus (LY L D m) _
    rw [hc]
    have := Stacks.RatioPullback.nvOpen_pullbackGlobalSections (ιY D) (tensorPowModule X L m)
      (Stacks.SectionsVanishingOnSubscheme.basisSection k f b i)
    show genericPoint (Yof D) ∈ nvOpen _ _
    rw [this]
    exact hi
  · intro a
    have hle : (ιY D) ⁻¹ᵁ nvOpen (tensorPowModule X L m)
        (Stacks.SectionsVanishingOnSubscheme.basisSection k f b i) ≤ (ιY D) ⁻¹ᵁ ⊤ :=
      fun _ _ => trivial
    show (ιY D).appLE _ _ le_rfl
        (ratio (Stacks.SectionsVanishingOnSubscheme.basisSection k f b) i (j a)) •
      (LY L D m).presheaf.map (homOfLE (le_top : (ιY D) ⁻¹ᵁ nvOpen (tensorPowModule X L m)
        (Stacks.SectionsVanishingOnSubscheme.basisSection k f b i) ≤ ⊤)).op
        (pullbackGlobalSections (ιY D) (tensorPowModule X L m)
          (Stacks.SectionsVanishingOnSubscheme.basisSection k f b i)) =
      (LY L D m).presheaf.map (homOfLE (le_top : (ιY D) ⁻¹ᵁ nvOpen (tensorPowModule X L m)
        (Stacks.SectionsVanishingOnSubscheme.basisSection k f b i) ≤ ⊤)).op
        (pullbackGlobalSections (ιY D) (tensorPowModule X L m)
          (Stacks.SectionsVanishingOnSubscheme.basisSection k f b (j a)))
    erw [KLOS.Bertini.CM.res_pullbackGlobalSections _ _ _ hle,
      KLOS.Bertini.CM.res_pullbackGlobalSections _ _ _ hle]
    have h1 := congrArg (pullbackSectionHom (ιY D) (tensorPowModule X L m)
      (nvOpen (tensorPowModule X L m) (Stacks.SectionsVanishingOnSubscheme.basisSection k f b i))
      ((ιY D) ⁻¹ᵁ nvOpen (tensorPowModule X L m)
        (Stacks.SectionsVanishingOnSubscheme.basisSection k f b i)) le_rfl)
      (ratio_smul (Stacks.SectionsVanishingOnSubscheme.basisSection k f b) i (j a))
    rw [pullbackSectionHom_smul] at h1
    erw [pullbackSectionHom_map _ _ _ _ le_top _ le_rfl hle,
      pullbackSectionHom_map _ _ _ _ le_top _ le_rfl hle] at h1
    exact h1

end KLOS.Bertini.Step

end
