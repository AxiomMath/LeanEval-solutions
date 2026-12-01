module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.BertiniDecomp.GFDProj
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.BertiniDecomp.GFDStar
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.BertiniDecomp.BDaFibre
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.Graph

set_option maxSynthPendingDepth 3

/-!
# Linear projection from a base point free `(m+2)`-tuple (helpers for `GFD.good_of_quasifinite`)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical Limits Stacks.Ample KLOS.Ji
  KLOS.Bertini.Hartshorne.Embed TopologicalSpace Topology

universe u

namespace KLOS.Ji.GFD

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)}
  {L : X.Modules} [IsInvertibleModule X L] {m : ℕ}

section Monoidal

attribute [local instance] Stacks.SheafOfModules.monoidalCategoryPresheafOfModules
  Stacks.SheafOfModules.symmetricCategoryPresheafOfModules
  Stacks.SheafInternalHom.isMonoidal_localIso
  Stacks.SheafInternalHom.isLocalization_sheafify Stacks.SheafInternalHom.monoidalCategory
  Stacks.SheafInternalHom.sheafifyMonoidal Stacks.SheafInternalHom.braidedCategory
  Stacks.SheafInternalHom.schemeMonoidalCategory
  Stacks.SectionRingGeometric.schemeBraidedCategory
  Stacks.SectionRingGeometric.schemePreadditive
  Stacks.SectionRingGeometric.schemeTensorRightAdditive

open Stacks.ProjectiveFromSections

/-- Adding a section to a generating family keeps it generating (copy of
`KLOS.Bertini.Hartshorne.Embed.generatesStalks_snoc`). -/
theorem generatesStalks_snoc' {Y : Scheme.{u}} {M : Y.Modules} [IsInvertibleModule Y M] {n : ℕ}
    {t : Fin (n + 1) → Γ(M, ⊤)} (ht : GeneratesStalks t) (σ : Γ(M, ⊤)) :
    GeneratesStalks (Fin.snoc (α := fun _ => Γ(M, ⊤)) t σ) := by
  intro x w
  obtain ⟨T, r, hw⟩ := ht x w
  refine ⟨T.map Fin.castSuccEmb, Fin.snoc (α := fun _ => Y.presheaf.stalk x)
    r 0, ?_⟩
  rw [hw, Finset.sum_map]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp

/-- **Naturality of the morphism attached to a family of sections** along a factorisation
`b = j ≫ a` of the structure map of the module: the sections pulled back along `b` define
`j ≫ φ` where `φ` is defined by the sections pulled back along `a`. -/
theorem toProjectiveSpaceOver_natural {U V Z S : Scheme.{u}} (j : U ⟶ V) (a : V ⟶ Z) (b : U ⟶ Z)
    (hab : j ≫ a = b) (L : Z.Modules) [IsInvertibleModule Z L] {n : ℕ} (σ : Fin (n + 1) → Γ(L, ⊤))
    (hσV : GeneratesStalks (fun i => pullbackGlobalSections a L (σ i)))
    (hσU : GeneratesStalks (fun i => pullbackGlobalSections b L (σ i)))
    (fV : V ⟶ S) (fU : U ⟶ S) (h : j ≫ fV = fU) :
    toProjectiveSpaceOver (fun i => pullbackGlobalSections b L (σ i)) hσU fU =
      j ≫ toProjectiveSpaceOver (fun i => pullbackGlobalSections a L (σ i)) hσV fV := by
  subst hab
  subst h
  haveI : IsInvertibleModule V ((Scheme.Modules.pullback a).obj L) :=
    Stacks.InvertiblePullback.isInvertibleModule_pullback a L
  haveI : IsInvertibleModule U ((Scheme.Modules.pullback j).obj ((Scheme.Modules.pullback a).obj L)) :=
    Stacks.InvertiblePullback.isInvertibleModule_pullback j _
  haveI : IsInvertibleModule U ((Scheme.Modules.pullback (j ≫ a)).obj L) :=
    Stacks.InvertiblePullback.isInvertibleModule_pullback (j ≫ a) L
  have hs' : GeneratesStalks (fun i => pullbackGlobalSections j ((Scheme.Modules.pullback a).obj L)
      (pullbackGlobalSections a L (σ i))) :=
    (Stacks.ProjectiveSpaceModuli.pullbackTuple j
      ⟨(Scheme.Modules.pullback a).obj L, inferInstance,
        fun i => pullbackGlobalSections a L (σ i), hσV⟩).generates
  have hnat := Stacks.ProjectiveFromSections.comp_toProjectiveSpaceOver
    (fun i => pullbackGlobalSections a L (σ i)) hσV fV (u := 𝟙 S) (g := j) (f' := j ≫ fV)
    (by simp) hs'
  rw [projectiveSpaceOverMap_id, Category.comp_id] at hnat
  rw [← hnat]
  let β : (Scheme.Modules.pullback j).obj ((Scheme.Modules.pullback a).obj L) ≅
      (Scheme.Modules.pullback (j ≫ a)).obj L := (Scheme.Modules.pullbackComp j a).app L
  have hfam : (fun i => pullbackGlobalSections (j ≫ a) L (σ i)) =
      fun i => Scheme.Modules.Hom.app β.hom ⊤ (pullbackGlobalSections j
        ((Scheme.Modules.pullback a).obj L) (pullbackGlobalSections a L (σ i))) := by
    funext i
    exact (AlgebraicGeometry.SectionsEqualizer.pullbackGlobalSections_comp j a L (σ i)).symm
  have ht'' : GeneratesStalks (fun i => Scheme.Modules.Hom.app β.hom ⊤ (pullbackGlobalSections j
        ((Scheme.Modules.pullback a).obj L) (pullbackGlobalSections a L (σ i)))) :=
    Stacks.ProductFamilyTwist.generatesStalks_congr β hs'
  rw [KLOS.Bertini.Hartshorne.Embed.toProjectiveSpaceOver_congr_family hfam hσU ht'' (j ≫ fV)]
  exact Stacks.AmpleFibreNeighbourhood.toProjectiveSpaceOver_congr (j ≫ fV) β _ hs' ht''

variable [IsProper f] (σ : Fin (m + 2) → Γ(L, ⊤))

theorem dim_graphFibre_tau_le_one (hB : baseLocus σ = ∅)
    (hfin : ∀ b : projectiveSpaceOver (m + 1) (Spec (.of k)),
      {x : X | ∃ hx : x ∈ baseFreeOpen σ, graphMap σ f ⟨x, hx⟩ = b}.Finite)
    (b : projectiveSpaceOver m (Spec (.of k))) :
    topologicalKrullDim {x : X | ∃ hx : x ∈ baseFreeOpen (fun i : Fin (m + 1) => σ i.castSucc),
      graphMap (fun i : Fin (m + 1) => σ i.castSucc) f ⟨x, hx⟩ = b} ≤ ((1 : ℕ) : WithBot ℕ∞) := by
  set τ : Fin (m + 1) → Γ(L, ⊤) := fun i => σ i.castSucc with hτ
  set U := baseFreeOpen τ with hU
  haveI : IsInvertibleModule U ((Scheme.Modules.pullback U.ι).obj L) :=
    Stacks.InvertiblePullback.isInvertibleModule_pullback U.ι L
  set M : U.toScheme.Modules := (Scheme.Modules.pullback U.ι).obj L with hM
  set fU : U.toScheme ⟶ Spec (.of k) := U.ι ≫ f with hfU
  set t : Fin (m + 1) → Γ(M, ⊤) := fun i => pullbackGlobalSections U.ι L (τ i) with ht_def
  have ht : GeneratesStalks t := generatesStalks_baseFreeOpen τ
  set s : Fin (m + 2) → Γ(M, ⊤) := fun i => pullbackGlobalSections U.ι L (σ i) with hs_def
  have hts : ∀ i, t i = s (Fin.castSucc i) := fun i => rfl
  have hs : GeneratesStalks s := by
    have h := generatesStalks_snoc' ht (s (Fin.last _))
    have e : (Fin.snoc (α := fun _ => Γ(M, ⊤)) t (s (Fin.last _))) = s := by
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp
      · simp [hts]
    rwa [e] at h
  set Φ := toProjectiveSpaceOver s hs fU with hΦ
  -- finiteness of the fibres of `Φ`
  set V0 := baseFreeOpen σ with hV0
  have hV0mem : ∀ x : X, x ∈ V0 := fun x => by
    show x ∈ (baseLocus σ)ᶜ
    simp [hB]
  let j : U.toScheme ⟶ V0.toScheme := IsOpenImmersion.lift V0.ι U.ι
    (by rw [Scheme.Opens.range_ι]; intro x _; exact ⟨⟨x, hV0mem x⟩, rfl⟩)
  have hj : j ≫ V0.ι = U.ι := IsOpenImmersion.lift_fac _ _ _
  have hΦj : Φ = j ≫ graphMap σ f :=
    toProjectiveSpaceOver_natural j V0.ι U.ι hj L σ (generatesStalks_baseFreeOpen σ) hs
      (V0.ι ≫ f) fU (by rw [← Category.assoc, hj])
  have hfinΦ : ∀ ζ, (Φ ⁻¹' {ζ}).Finite := by
    intro ζ
    refine ((hfin ζ).preimage U.ι.isOpenEmbedding.injective.injOn).subset ?_
    intro u hu
    refine ⟨hV0mem _, ?_⟩
    have h1 : (⟨U.ι u, hV0mem _⟩ : V0.toScheme) = j u := by
      apply Subtype.ext
      have := congrArg (fun φ => φ u) hj
      exact this.symm
    rw [h1]
    have h2 : Φ u = ζ := hu
    rw [hΦj] at h2
    exact h2
  -- finiteness/noetherianity
  haveI : TopologicalSpace.NoetherianSpace X := by
    haveI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
    haveI : CompactSpace X := (quasiCompact_iff_compactSpace f).1 inferInstance
    haveI : AlgebraicGeometry.IsNoetherian X := AlgebraicGeometry.IsNoetherian.mk
    infer_instance
  haveI : LocallyOfFiniteType fU := inferInstance
  haveI : TopologicalSpace.NoetherianSpace U.toScheme :=
    TopologicalSpace.NoetherianSpace.set (U : Set X)
  haveI : QuasiCompact fU := by
    haveI : CompactSpace U.toScheme := inferInstanceAs (CompactSpace ↥(U : Set X))
    exact (quasiCompact_iff_compactSpace fU).2 inferInstance
  set gP := projectiveSpaceOver (m + 1) (Spec (.of k)) ↘ Spec (.of k) with hgP
  set gQ := projectiveSpaceOver m (Spec (.of k)) ↘ Spec (.of k) with hgQ
  have hΦfst : Φ ≫ gP = fU := toProjectiveSpaceOver_fst s hs fU
  have hqfst : graphMap τ f ≫ gQ = fU := toProjectiveSpaceOver_fst t ht fU
  haveI : LocallyOfFiniteType Φ := @LocallyOfFiniteType.of_comp _ _ _ Φ gP (by rw [hΦfst]; infer_instance)
  haveI : LocallyQuasiFinite Φ := LocallyQuasiFinite.of_finite_preimage_singleton Φ hfinΦ
  -- dimension of the closure of `b`
  obtain ⟨e, he⟩ : ∃ e : ℕ, topologicalKrullDim
      (closure {b} : Set (projectiveSpaceOver m (Spec (.of k)))) = (e : WithBot ℕ∞) := by
    haveI : Nonempty (closure {b} : Set (projectiveSpaceOver m (Spec (.of k)))) :=
      ⟨⟨b, subset_closure rfl⟩⟩
    have hle : topologicalKrullDim (closure {b} : Set (projectiveSpaceOver m (Spec (.of k)))) ≤
        (m : WithBot ℕ∞) := by
      refine (KLOS.Bertini.topologicalKrullDim_mono (Set.subset_univ _)).trans ?_
      rw [KLOS.Bertini.topologicalKrullDim_univ]
      exact (KLOS.Ji.Abstract.topologicalKrullDim_projectiveSpaceOver_field (k := k) m).le
    obtain ⟨d, hd, -⟩ := BDa.exists_nat_of_lt BDa.topologicalKrullDim_ne_bot
      (lt_of_le_of_lt hle (by exact_mod_cast Nat.lt_succ_self m) : _ < ((m + 1 : ℕ) : WithBot ℕ∞))
    exact ⟨d, hd⟩
  have hpts : ∀ g ∈ graphMap τ f ⁻¹' {b},
      topologicalKrullDim (closure {g} : Set U.toScheme) ≤ ((e + 1 : ℕ) : WithBot ℕ∞) := by
    intro g hg
    have hgb : graphMap τ f g = b := hg
    obtain ⟨i, hi⟩ := exists_mem_nvCover_of_generatesStalks t ht g
    haveI : LocallyQuasiFinite
        (Stacks.ProjectiveSpaceChartRatio.toPolynomialModel s hs fU) := by
      unfold Stacks.ProjectiveSpaceChartRatio.toPolynomialModel
      infer_instance
    have hT := dim_closure_le_chart s hs ht fU i g hi
    have hiso : topologicalKrullDim (closure {(Stacks.ProjectiveSpaceChartRatio.toPolynomialModel t ht fU) g} :
        Set (AlgebraicGeometry.Proj (Stacks.AlgebraicGeometry.ProjPolyChart.polyGrading k m))) ≤
        topologicalKrullDim (closure {b} : Set (projectiveSpaceOver m (Spec (.of k)))) := by
      have e : (Stacks.ProjectiveSpaceChartRatio.toPolynomialModel t ht fU) g =
          (Stacks.AlgebraicGeometry.ProjBaseChange.polynomialComparison k m).iso.hom
            (graphMap τ f g) := rfl
      rw [e, hgb]
      exact dim_closure_le_of_isIso
        (Stacks.AlgebraicGeometry.ProjBaseChange.polynomialComparison k m).iso.hom b
    refine hT.trans ?_
    calc _ ≤ topologicalKrullDim (closure {b} : Set (projectiveSpaceOver m (Spec (.of k)))) + 1 := by
          gcongr
      _ = _ := by rw [he]; norm_cast
  have hdim := BDa.dim_fibre_le fU gQ (graphMap τ f) hqfst b he hpts
  -- transfer to the subspace of `X`
  let kmap : {x : X | ∃ hx : x ∈ baseFreeOpen τ, graphMap τ f ⟨x, hx⟩ = b} →
      (graphMap τ f ⁻¹' {b} : Set U.toScheme) :=
    fun x => ⟨⟨x.1, x.2.choose⟩, x.2.choose_spec⟩
  have hk : Continuous kmap :=
    Continuous.subtype_mk (Continuous.subtype_mk continuous_subtype_val _) _
  have hkind : Topology.IsInducing kmap := by
    refine Topology.IsInducing.of_comp (g := fun v : (graphMap τ f ⁻¹' {b} : Set U.toScheme) =>
      U.ι v.1) hk (U.ι.continuous.comp continuous_subtype_val) ?_
    exact Topology.IsInducing.subtypeVal
  exact hkind.topologicalKrullDim_le.trans hdim
/-- The base locus of the first `m+1` sections of a base point free `(m+2)`-tuple is finite:
it lies in the preimage of the centre of projection. -/
theorem finite_baseLocus_tau (hB : baseLocus σ = ∅)
    (hfin : ∀ b : projectiveSpaceOver (m + 1) (Spec (.of k)),
      {x : X | ∃ hx : x ∈ baseFreeOpen σ, graphMap σ f ⟨x, hx⟩ = b}.Finite) :
    (baseLocus (fun i : Fin (m + 1) => σ i.castSucc)).Finite := by
  set V0 := baseFreeOpen σ with hV0
  have hV0mem : ∀ x : X, x ∈ V0 := fun x => by
    show x ∈ (baseLocus σ)ᶜ
    simp [hB]
  haveI : IsInvertibleModule V0 ((Scheme.Modules.pullback V0.ι).obj L) :=
    Stacks.InvertiblePullback.isInvertibleModule_pullback V0.ι L
  refine ((finite_compl_projUOpen k m).biUnion fun z _ => hfin z).subset ?_
  intro x hx
  simp only [Set.mem_iUnion, Set.mem_setOf_eq, exists_prop]
  refine ⟨graphMap σ f ⟨x, hV0mem x⟩, ?_, hV0mem x, rfl⟩
  intro hmem
  -- `Ψ x ∈ D₊(T_k)` for some `k ≤ m`, so `σ_k x ≠ 0`
  obtain ⟨k0, hk0⟩ := TopologicalSpace.Opens.mem_iSup.1 hmem
  have hpre := preimage_standardChart_toProjectiveSpaceOver (V0.ι ≫ f)
    (generatesStalks_baseFreeOpen σ) (Fin.castSucc k0)
  have hmem2 : (⟨x, hV0mem x⟩ : V0.toScheme) ∈
      nvCover (fun i => pullbackGlobalSections V0.ι L (σ i)) (Fin.castSucc k0) := by
    rw [← hpre]; exact hk0
  have h3 : (⟨x, hV0mem x⟩ : V0.toScheme) ∈ Stacks.Ample.nonvanishingLocus
      ((Scheme.Modules.pullback V0.ι).obj L) (pullbackGlobalSections V0.ι L (σ k0.castSucc)) := by
    have this : (⟨x, hV0mem x⟩ : V0.toScheme) ∈ Stacks.NonvanishingOpen.nonvanishingOpen _
        ((Scheme.Modules.pullback V0.ι).obj L) (pullbackGlobalSections V0.ι L (σ k0.castSucc)) :=
      hmem2
    exact (Stacks.NonvanishingOpen.mem_nonvanishingOpen _ _ _ _).1 this
  have h4 : V0.ι (⟨x, hV0mem x⟩ : V0.toScheme) ∈ Stacks.Ample.nonvanishingLocus L (σ k0.castSucc) := by
    have h5 : (⟨x, hV0mem x⟩ : V0.toScheme) ∈ V0.ι ⁻¹' Stacks.Ample.nonvanishingLocus L (σ k0.castSucc) := by
      rw [Stacks.NonvanishingPullback.preimage_nonvanishingLocus_pullbackGlobalSections]
      exact h3
    exact h5
  rw [AlgebraicGeometry.mem_nonvanishingLocus_iff_notMem_supportSet_zeroScheme] at h4
  exact h4 (hx k0)

end Monoidal

end KLOS.Ji.GFD

end
