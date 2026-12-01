module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Tuple.External
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Tuple.Induction
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Step.Main
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Reconstruction.Package.Koszul.Base

set_option maxSynthPendingDepth 3

/-!
# Uniform Bertini step with a base *set* `P` of small dimension

Generalisation of `KLOS.Bertini.Step.isGeneral_step` (finite set `P` of closed points, `dim D ≥ 2`)
to an arbitrary set `P` with `dim closure P ≤ b` and `dim D ≥ b + 2` (we use `P = {z}`, `b = 1`).
The finiteness / closedness of `P` was only used to see that certain points lie outside
`closure P`; this is replaced by a dimension count.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Stacks.Chow Stacks.Ample
  Stacks.SectionsVanishingOnSubscheme KLOS.Bertini KLOS.Bertini.Step CategoryTheory.Limits
  Stacks.ProjectiveFromSections Stacks.ProjectiveSpaceChartRatio

universe u

namespace KLOS.Bertini.StepB

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
  (L : X.Modules) [IsInvertibleModule X L]

theorem two_le_of_bd {bd : ℕ} {d : WithBot ℕ∞} (h : ((bd + 2 : ℕ) : WithBot ℕ∞) ≤ d) :
    (2 : WithBot ℕ∞) ≤ d :=
  le_trans (by exact_mod_cast (by omega : 2 ≤ bd + 2)) h

/-- A point whose closure has dimension `> bd` lies outside `closure P`. -/
theorem notMem_closure_of_dim {P : Set X} {bd : ℕ}
    (hPb : topologicalKrullDim (closure P) ≤ (bd : WithBot ℕ∞)) {x : X}
    (hx : (bd : WithBot ℕ∞) < topologicalKrullDim (closure {x} : Set X)) : x ∉ closure P := by
  intro h
  have hsub : (closure {x} : Set X) ⊆ closure P :=
    closure_minimal (by simpa using h) isClosed_closure
  exact absurd (hx.trans_le ((topologicalKrullDim_le_of_subset hsub).trans hPb)) (lt_irrefl _)

/-- A point whose closure has dimension `> bd` is not in the support of the vanishing ideal of
`closure P`. -/
theorem notMem_support_of_dim (P : Set X) (bd : ℕ)
    (hPb : topologicalKrullDim (closure P) ≤ (bd : WithBot ℕ∞)) (x : X)
    (hx : (bd : WithBot ℕ∞) < topologicalKrullDim (closure {x} : Set X)) :
    x ∈ (Scheme.IdealSheafData.vanishingIdeal
      (⟨closure P, isClosed_closure⟩ : TopologicalSpace.Closeds X)).support.compl := by
  have hsupp := Scheme.IdealSheafData.coe_support_vanishingIdeal
    (⟨closure P, isClosed_closure⟩ : TopologicalSpace.Closeds X)
  intro hmem
  apply notMem_closure_of_dim hPb hx
  have := hmem
  change x ∈ ((Scheme.IdealSheafData.vanishingIdeal
    (⟨closure P, isClosed_closure⟩ : TopologicalSpace.Closeds X)).support : Set X) at this
  rw [hsupp] at this
  exact this

/-- The generic point of `Y` maps outside `closure P`. -/
theorem genericPoint_Yof_notMem (P : Set X) (bd : ℕ)
    (hPb : topologicalKrullDim (closure P) ≤ (bd : WithBot ℕ∞))
    (D : X.IdealSheafData) (hirr : IsIrreducible (D.support : Set X))
    (hdim : ((bd + 2 : ℕ) : WithBot ℕ∞) ≤ topologicalKrullDim (D.support : Set X)) :
    haveI := StacksTag09NX.isIntegral_subscheme_vanishingIdeal_of_isIrreducible _ hirr
    (ιY D).base (genericPoint (Yof D)) ∉ closure P := by
  haveI := StacksTag09NX.isIntegral_subscheme_vanishingIdeal_of_isIrreducible _ hirr
  set x : X := (ιY D).base (genericPoint (Yof D)) with hxdef
  have hsub : (D.support : Set X) ⊆ closure {x} := by
    have hr : Set.range (ιY D).base = (D.support : Set X) := by
      simpa using Scheme.IdealSheafData.range_subschemeι_vanishingIdeal D.support
    rw [← hr]
    rintro _ ⟨y, rfl⟩
    have hy : y ∈ closure ({genericPoint (Yof D)} : Set (Yof D)) := by
      rw [(genericPoint_spec (Yof D)).def]; trivial
    exact specializes_iff_mem_closure.1
        ((specializes_iff_mem_closure.2 hy).map (ιY D).base.hom.continuous)
  refine notMem_closure_of_dim hPb ?_
  refine lt_of_lt_of_le (lt_of_lt_of_le ?_ hdim) (topologicalKrullDim_le_of_subset hsub)
  exact_mod_cast (by omega : bd < bd + 2)

/-- A point of `D.support` (its generic point) whose closure has dimension `> bd`. -/
theorem exists_dim_genericPoint (D : X.IdealSheafData) (hirr : IsIrreducible (D.support : Set X))
    (bd : ℕ) (hdim : ((bd + 2 : ℕ) : WithBot ℕ∞) ≤ topologicalKrullDim (D.support : Set X)) :
    ∃ η : X, η ∈ (D.support : Set X) ∧
      (bd : WithBot ℕ∞) < topologicalKrullDim (closure {η} : Set X) := by
  obtain ⟨η, hη⟩ := QuasiSober.sober hirr.closure isClosed_closure
  have hcl : closure {η} = (D.support : Set X) := by
    rw [hη.def, D.support.isClosed.closure_eq]
  refine ⟨η, hcl ▸ subset_closure rfl, ?_⟩
  rw [hcl]
  refine lt_of_lt_of_le ?_ hdim
  exact_mod_cast (by omega : bd < bd + 2)

attribute [local instance] Stacks.SectionsVanishingOnSubscheme.isInvertible_of_isInvertibleModule

attribute [local instance] Stacks.SectionsVanishingOnSubscheme.isInvertible_of_isInvertibleModule

theorem imageDimGE_VY' [IsProper f] (P : Set X) (bd : ℕ) (hPb : topologicalKrullDim (closure P) ≤ (bd : WithBot ℕ∞))
    (m : ℤ)
    (h : GeneratesOffSupport k f
      (Scheme.IdealSheafData.vanishingIdeal ⟨closure P, isClosed_closure⟩) L m)
    (himm : ∀ (N : ℕ) (b : Module.Basis (Fin (N + 1)) k (vanishingSections k f
        (Scheme.IdealSheafData.vanishingIdeal ⟨closure P, isClosed_closure⟩) L m)),
      IsImmersion (toProjectiveSpaceOfVanishingSections k f b h))
    [FiniteDimensional k (VS f L P m)] (D : X.IdealSheafData)
    (hirr : IsIrreducible (D.support : Set X))
    (hdim : ((bd + 2 : ℕ) : WithBot ℕ∞) ≤ topologicalKrullDim (D.support : Set X)) :
    haveI := StacksTag09NX.isIntegral_subscheme_vanishingIdeal_of_isIrreducible _ hirr
    ImageDimGE 2 (VY f L D P m) := by
  haveI := StacksTag09NX.isIntegral_subscheme_vanishingIdeal_of_isIrreducible _ hirr
  set I := Scheme.IdealSheafData.vanishingIdeal (⟨closure P, isClosed_closure⟩ : TopologicalSpace.Closeds X)
    with hI
  have hηP := genericPoint_Yof_notMem P bd hPb D hirr hdim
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
    rw [this]; exact two_le_of_bd hdim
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


variable {f L}

/-- A codimension-one point of `Y` maps to a point whose closure has dimension `> bd`. -/
theorem dim_codimOne [IsProper f] (D : X.IdealSheafData) [IsIntegral (Yof D)] (P : Set X)
    (bd : ℕ) (hPb : topologicalKrullDim (closure P) ≤ (bd : WithBot ℕ∞))
    (hdim : ((bd + 2 : ℕ) : WithBot ℕ∞) ≤ topologicalKrullDim (D.support : Set X))
    (y : KLOS.CodimOne (Yof D)) :
    (bd : WithBot ℕ∞) < topologicalKrullDim (closure {(ιY D).base y.1} : Set X) := by
  haveI : LocallyOfFiniteType (gY f D) := inferInstance
  have h1 := CM.dim_closure_add_coheight (gY f D) y.1
  have h2 : topologicalKrullDim (Yof D) = topologicalKrullDim (D.support : Set X) := by
    have := Tuple.topologicalKrullDim_support_subscheme (Dred D)
    rw [Scheme.IdealSheafData.coe_support_vanishingIdeal] at this
    exact this
  have himg : closure {(ιY D).base y.1} = (ιY D).base '' closure {y.1} := by
    rw [← (ιY D).isClosedEmbedding.isClosedMap.closure_image_eq_of_continuous (ιY D).continuous,
      Set.image_singleton]
  have h3 : topologicalKrullDim (closure {(ιY D).base y.1} : Set X) =
      topologicalKrullDim (closure {y.1} : Set (Yof D)) := by
    rw [himg]
    exact KLOS.KoszulBase.topologicalKrullDim_image_of_isEmbedding
      (ιY D).isClosedEmbedding.isEmbedding _
  rw [y.2, h2] at h1
  rw [h3]
  by_contra hle
  push Not at hle
  have h4 : topologicalKrullDim (closure {y.1} : Set (Yof D)) + ((1 : ℕ∞) : WithBot ℕ∞) ≤
      (bd : WithBot ℕ∞) + ((1 : ℕ∞) : WithBot ℕ∞) := add_le_add_left hle _
  rw [h1] at h4
  have h5 := hdim.trans h4
  have h6 : ((bd + 2 : ℕ) : WithBot ℕ∞) ≤ ((bd + 1 : ℕ) : WithBot ℕ∞) := by
    simpa using h5
  have := WithBot.coe_le_coe.1 h6
  have := ENat.coe_le_coe.1 this
  omega

/-- The restricted system `V_Y` has no fixed component. -/
theorem isMobile_VY_aux [IsProper f] (P : Set X) (bd : ℕ) (hPb : topologicalKrullDim (closure P) ≤ (bd : WithBot ℕ∞))
    (m : ℤ)
    (h : GeneratesOffSupport k f
      (Scheme.IdealSheafData.vanishingIdeal ⟨closure P, isClosed_closure⟩) L m)
    (D : X.IdealSheafData) [IsIntegral (Yof D)]
    (hdim : ((bd + 2 : ℕ) : WithBot ℕ∞) ≤ topologicalKrullDim (D.support : Set X)) :
    IsMobile (VY f L D P m) := by
  intro y
  have hnc := dim_codimOne (f := f) D P bd hPb hdim y
  have hx := notMem_support_of_dim P bd hPb _ hnc
  obtain ⟨t, ht⟩ := exists_sec_notMem_zeroLocus _ m h _ hx
  haveI : IsInvertibleModule X (tensorPowModule X L m) := isInvertibleModule_tensorPowModule X L m
  haveI : IsInvertibleModule (Yof D) (LY L D m) :=
    Stacks.InvertiblePullback.isInvertibleModule_pullback (ιY D) (tensorPowModule X L m)
  refine ⟨(resY f L D P m t : Γ(LY L D m, ⊤)), ⟨t, rfl⟩, ?_⟩
  show y.1 ∉ zeroLocus (LY L D m)
    (pullbackGlobalSections (ιY D) (tensorPowModule X L m) (sec t))
  rw [notMem_zeroLocus_iff]
  have hnv := Stacks.NonvanishingPullback.preimage_nonvanishingLocus_pullbackGlobalSections
    (ιY D) (tensorPowModule X L m) (sec t)
  have hx' : (ιY D).base y.1 ∈ nonvanishingLocus (tensorPowModule X L m) (sec t) :=
    (notMem_zeroLocus_iff _ _).1 ht
  have : y.1 ∈ (ιY D).base ⁻¹' nonvanishingLocus (tensorPowModule X L m) (sec t) := hx'
  rw [hnv] at this
  exact this

/-- **(T3)** -/
theorem exists_not_subset_zeroLocus_aux (P : Set X) (bd : ℕ) (hPb : topologicalKrullDim (closure P) ≤ (bd : WithBot ℕ∞)) (m : ℤ)
    (h : GeneratesOffSupport k f
      (Scheme.IdealSheafData.vanishingIdeal ⟨closure P, isClosed_closure⟩) L m)
    (D : X.IdealSheafData) (hirr : IsIrreducible (D.support : Set X))
    (hdim : ((bd + 2 : ℕ) : WithBot ℕ∞) ≤ topologicalKrullDim (D.support : Set X)) :
    ∃ t : VS f L P m, ¬ (D.support : Set X) ⊆ zeroLocus (tensorPowModule X L m) (sec t) := by
  obtain ⟨η, hη, hηc⟩ := exists_dim_genericPoint D hirr bd hdim
  obtain ⟨t, ht⟩ := exists_sec_notMem_zeroLocus _ m h η
    (notMem_support_of_dim P bd hPb η hηc)
  exact ⟨t, fun hsub => ht (hsub hη)⟩


/-- **One uniform Bertini step with base `closure P` of dimension `≤ b`.**  Given `m` with
`GoodDeg f L P m`, `D` geometrically irreducible of dimension `≥ b + 2`: for a general
`s ∈ V_m(P)`, every closed subscheme with support `D ∩ Z(s)` is geometrically irreducible and
`D ⊄ Z(s)`. -/
theorem isGeneral_step_base [CharZero k] [IsProper f] (hL : IsAmple X L) (P : Set X) (b : ℕ)
    (hPb : topologicalKrullDim (closure P) ≤ (b : WithBot ℕ∞)) (m : ℤ)
    (hm : Step.GoodDeg f L P m) [FiniteDimensional k (Step.VS f L P m)] (D : X.IdealSheafData)
    (hD : Tuple.GI f D)
    (hdim : ((b + 2 : ℕ) : WithBot ℕ∞) ≤ topologicalKrullDim (D.support : Set X)) :
    IsGeneral (k := k) (V := Step.VS f L P m) (fun s =>
      (∀ J : X.IdealSheafData,
        J.support = (D ⊔ zeroSchemeOfSection X (tensorPowModule X L m) (sec s)).support →
          Tuple.GI f J) ∧
      ¬ (D.support : Set X) ⊆ zeroLocus (tensorPowModule X L m) (sec s)) := by
  classical
  obtain ⟨hgen, himm⟩ := hm
  haveI : Infinite k := CharZero.infinite k
  have hirr : IsIrreducible (D.support : Set X) := hD.isIrreducible
  haveI := Step.isIntegral_Yof D hirr
  haveI : IsProper (Step.gY f D) := inferInstance
  haveI : IsInvertibleModule X (tensorPowModule X L m) := isInvertibleModule_tensorPowModule X L m
  haveI : IsInvertibleModule (Step.Yof D) (Step.LY L D m) :=
    Stacks.InvertiblePullback.isInvertibleModule_pullback (Step.ιY D) (tensorPowModule X L m)
  haveI : FiniteDimensional k (Step.VY f L D P m) := by unfold Step.VY; infer_instance
  let K := AlgebraicClosure k
  haveI : IsAlgClosure k K := inferInstance
  have hK : IrreducibleSpace (baseChange (Step.gY f D) K) :=
    Step.irreducibleSpace_baseChange_Yof (f := f) K D hD
  have G1 := isGeneral_geometrically_irreducible_locus (Step.gY f D) (Step.VY f L D P m)
    (isMobile_VY_aux P b hPb m hgen D hdim)
    (imageDimGE_VY' f L P b hPb m hgen himm D hirr hdim) K hK
  let r : Step.VS f L P m →ₗ[k] Step.VY f L D P m := (Step.resY f L D P m).rangeRestrict
  have G2 := IsGeneral.comap_surj r (LinearMap.surjective_rangeRestrict _) G1
  obtain ⟨t, ht⟩ := exists_not_subset_zeroLocus_aux P b hPb m hgen D hirr hdim
  refine (G2.and (Step.isGeneral_not_subset_zeroLocus_aux P m D ⟨t, ht⟩)).mono ?_
  rintro s ⟨hs1, hs2⟩
  refine ⟨?_, hs2⟩
  intro J hJ
  refine Step.GI_of_irreducible_baseChange (f := f) K _ ?_
  have h3 := Step.irreducible_baseChange_of_Y (f := f) K D
    (zeroLocus (tensorPowModule X L m) (sec s)) (by
      rw [← Step.locus_resY (f := f) (L := L) D P m s (r s).2]; exact hs1)
  rw [hJ, Scheme.IdealSheafData.support_sup]
  exact h3

end KLOS.Bertini.StepB

end
