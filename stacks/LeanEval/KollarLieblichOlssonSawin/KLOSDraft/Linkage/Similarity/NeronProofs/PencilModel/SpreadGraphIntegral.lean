module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.SpreadHyp
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.Graph
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.SpreadAuxV
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.SpreadAuxEqB
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.SpreadGraphIntegralAux
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.SpreadGraphIntegralChart
public import StacksFrontier.AlgebraicGeometry.NonvanishingOpen.Basic

set_option maxSynthPendingDepth 3

/-!
# `Γ` is integral
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite KLOS.Neron Stacks.SheafOfModules
  Polynomial

universe u

namespace KLOS.Lsim

variable {S : Scheme.{u}} {K : Type u} [Field K] {gS : S ⟶ Spec (.of K)}
  {L : S.Modules} [SheafOfModules.IsInvertible S.presheaf S.ringCatSheaf.2 L]
  {s₀ s₁ : Γ(L, ⊤)} {r : ℕ} {p : Fin r → S} {V : S.Opens} {G : Set K}
  {J : Type} [Fintype J] {B : J → CodimOne S}

/-- Some point of `S` is not in the zero set of `s₁` (the pencil is not constant at infinity). -/
theorem exists_not_mem_zeroSetOf_s₁ (H : PencilHyp gS L s₀ s₁ r p V G J B) :
    ∃ x : S, x ∉ zeroSetOf L s₁ := by
  by_contra hcon
  push Not at hcon
  obtain ⟨j, u, hcl⟩ := H.hBirr
  have hb : (B j).1 ∈ zeroSetOf L (pencilSec L s₀ s₁ u gS) :=
    hcl ▸ subset_closure (Set.mem_singleton _)
  have hb1 : (B j).1 ∈ zeroSetOf L s₁ := hcon _
  have hb0 : (B j).1 ∈ zeroSetOf L s₀ :=
    mem_zeroSetOf_of_add_smul L s₀ s₁ (algebraMapΓ gS u) (B j).1 hb hb1
  obtain ⟨i, hi⟩ : (B j).1 ∈ Set.range p := H.hbase ▸ ⟨hb0, hb1⟩
  apply not_isClosed_codimOne H.hS H.hdim (B j)
  rw [← hi]
  exact H.hpc i

theorem open_inter_nonempty {X : Type*} [TopologicalSpace X] [IrreducibleSpace X] {u v : Set X}
    (hu : IsOpen u) (hv : IsOpen v) (hu' : u.Nonempty) (hv' : v.Nonempty) : (u ∩ v).Nonempty := by
  obtain ⟨x, -, hx⟩ := (IrreducibleSpace.isIrreducible_univ X).isPreirreducible u v hu hv
    (by simpa using hu') (by simpa using hv')
  exact ⟨x, hx⟩

/-- On a nonempty affine open `U` where `s₀, s₁` are given by `a₀, a₁ ∈ Γ(U)`, the pencil
`a₀ + a₁ X` generates a prime ideal of `Γ(U)[X]`. -/
theorem isPrime_span_chart (H : PencilHyp gS L s₀ s₁ r p V G J B) {U : S.Opens}
    [IsAffine U.toScheme] (hne : (U : Set S).Nonempty) (a₀ a₁ : Γ(U.toScheme, ⊤))
    (h₀ : ∀ y : U.toScheme, U.ι.base y ∈ zeroSetOf L s₀ ↔
      a₀ ∈ (U.toScheme.toSpecΓ.base y).asIdeal)
    (h₁ : ∀ y : U.toScheme, U.ι.base y ∈ zeroSetOf L s₁ ↔
      a₁ ∈ (U.toScheme.toSpecΓ.base y).asIdeal) :
    (Ideal.span {(C a₀ + Polynomial.X * C a₁ : Γ(U.toScheme, ⊤)[X])}).IsPrime := by
  haveI := H.isIntegral
  haveI := H.isLocallyNoetherian
  haveI := H.hS.irreducible
  haveI : Nonempty U.toScheme := ⟨⟨hne.some, hne.some_mem⟩⟩
  haveI : IsIntegral U.toScheme := isIntegral_of_isOpenImmersion U.ι
  haveI : IsDomain Γ(U.toScheme, ⊤) := inferInstance
  haveI : IsNoetherianRing Γ(U.toScheme, ⊤) :=
    IsLocallyNoetherian.component_noetherian ⟨⊤, isAffineOpen_top _⟩
  -- points of `U` over primes
  have hpt : ∀ Q : Spec Γ(U.toScheme, ⊤), ∃ y : U.toScheme, U.toScheme.toSpecΓ.base y = Q :=
    fun Q => ⟨(inv U.toScheme.toSpecΓ).base Q, by
      rw [← Scheme.Hom.comp_apply, IsIso.inv_hom_id]; rfl⟩
  -- the local ring at such a point is the localization
  have hloc : ∀ y : U.toScheme, ∃ _ : Algebra Γ(U.toScheme, ⊤) (U.toScheme.presheaf.stalk y),
      IsLocalization (U.toScheme.toSpecΓ.base y).asIdeal.primeCompl (U.toScheme.presheaf.stalk y) := by
    intro y
    letI := TopCat.Presheaf.algebra_section_stalk U.toScheme.presheaf (U := ⊤) ⟨y, trivial⟩
    have h := (isAffineOpen_top U.toScheme).isLocalization_stalk ⟨y, trivial⟩
    have e : (isAffineOpen_top U.toScheme).primeIdealOf ⟨y, trivial⟩ = U.toScheme.toSpecΓ y := by
      rw [IsAffineOpen.primeIdealOf_eq_map_closedPoint, Scheme.toSpecΓ_apply]
      rfl
    rw [e] at h
    exact ⟨inferInstance, h⟩
  haveI : IsIntegrallyClosed Γ(U.toScheme, ⊤) := by
    refine IsIntegrallyClosed.of_localization_maximal (fun P _ hPm => ?_)
    obtain ⟨y, hy⟩ := hpt ⟨P, hPm.isPrime⟩
    obtain ⟨hal, hl⟩ := hloc y
    have hPe : P = (U.toScheme.toSpecΓ.base y).asIdeal := by rw [hy]
    subst hPe
    haveI := hl
    haveI : IsIntegrallyClosed (S.presheaf.stalk (U.ι.base y)) := (H.hS.normal _).2
    haveI : IsIntegrallyClosed (U.toScheme.presheaf.stalk y) :=
      IsIntegrallyClosed.of_equiv (asIso (U.ι.stalkMap y)).commRingCatIsoToRingEquiv
    exact IsIntegrallyClosed.of_equiv
      (IsLocalization.algEquiv (U.toScheme.toSpecΓ.base y).asIdeal.primeCompl
        (U.toScheme.presheaf.stalk y)
        (Localization.AtPrime (U.toScheme.toSpecΓ.base y).asIdeal)).toRingEquiv
  refine isPrime_span_pencil a₀ a₁ ?_ ?_
  · intro ha
    obtain ⟨x₀, hx₀⟩ := exists_not_mem_zeroSetOf_s₁ H
    have hopen : IsOpen {x : S | x ∉ zeroSetOf L s₁} := by
      have := Stacks.NonvanishingOpen.isOpen_nonvanishingLocus S L s₁
      simpa [zeroSetOf] using this
    obtain ⟨z, hzU, hz⟩ := open_inter_nonempty U.isOpen hopen hne ⟨x₀, hx₀⟩
    have hz' : z ∈ Set.range U.ι.base := by rw [Scheme.Opens.range_ι]; exact hzU
    obtain ⟨y, rfl⟩ := hz'
    exact hz ((h₁ y).2 (ha ▸ Ideal.zero_mem _))
  · intro P hP hPh ⟨hP0, hP1⟩
    obtain ⟨y, hy⟩ := hpt ⟨P, hP⟩
    have hP' : (U.toScheme.toSpecΓ.base y).asIdeal = P := by rw [hy]
    obtain ⟨hal, hl⟩ := hloc y
    have hdim := ringKrullDim_stalk_eq_coheight y
    rw [@IsLocalization.AtPrime.ringKrullDim_eq_height _ _ _ _ (U.toScheme.presheaf.stalk y) _ hal hl,
      hP', hPh] at hdim
    have hc : Order.coheight (U.ι.base y) = 1 := by
      rw [coheight_eq_of_isOpenImmersion U.ι]
      exact_mod_cast hdim.symm
    have hy0 := (h₀ y).2 (hP' ▸ hP0)
    have hy1 := (h₁ y).2 (hP' ▸ hP1)
    obtain ⟨i, hi⟩ : U.ι.base y ∈ Set.range p := H.hbase ▸ ⟨hy0, hy1⟩
    apply not_isClosed_codimOne H.hS H.hdim ⟨_, hc⟩
    simp only
    rw [← hi]
    exact H.hpc i

/-- Every point of `S` has an open neighbourhood `U` over which `Γ` is integral and nonempty. -/
theorem exists_chart_integral (H : PencilHyp gS L s₀ s₁ r p V G J B) (x : S) :
    ∃ U : S.Opens, x ∈ U ∧ IsIntegral (graphToS L s₀ s₁ ⁻¹ᵁ U).toScheme := by
  obtain ⟨U, hU, hxU, a₀, a₁, h₀, h₁, ⟨e⟩⟩ := graphZ_chart' (L := L) (s₀ := s₀) (s₁ := s₁) x
  haveI := isPrime_span_chart H ⟨x, hxU⟩ a₀ a₁ h₀ h₁
  haveI : IsDomain (PencilRing a₀ a₁) := Ideal.Quotient.isDomain _
  haveI : IsDomain (CommRingCat.of (PencilRing a₀ a₁)) := ‹_›
  exact ⟨U, hxU, IsIntegral.of_isIso e.inv⟩

/-- The nonvanishing locus of `s₁` as an open of `S`. -/
def nvOpen (L : S.Modules) [SheafOfModules.IsInvertible S.presheaf S.ringCatSheaf.2 L]
    (s₁ : Γ(L, ⊤)) : S.Opens :=
  haveI : Stacks.Ample.IsInvertibleModule S L := inferInstance
  ⟨Stacks.Ample.nonvanishingLocus L s₁, Stacks.NonvanishingOpen.isOpen_nonvanishingLocus S L s₁⟩

theorem mem_nvOpen {y : S} : y ∈ nvOpen L s₁ ↔ y ∉ zeroSetOf L s₁ := by
  simp [nvOpen, zeroSetOf]

/-- `π : Γ ⟶ S` is surjective over the locus `s₁ ≠ 0`. -/
theorem exists_graph_pt_over {y : S} (hy : y ∉ zeroSetOf L s₁) :
    ∃ w : graphZ L s₀ s₁, (graphToS L s₀ s₁).base w = y := by
  have hU : ∀ x ∈ nvOpen L s₁, x ∉ zeroSetOf L s₁ := fun x hx => mem_nvOpen.1 hx
  obtain ⟨g', hg', hcomm⟩ := exists_isIso_graphZ_restrict (L := L) (s₀ := s₀) (s₁ := s₁)
    (nvOpen L s₁) hU
  haveI := hg'
  obtain ⟨t, ht⟩ := Surjective.surj (f := g') (⟨y, mem_nvOpen.2 hy⟩ : (nvOpen L s₁).toScheme)
  refine ⟨(graphToS L s₀ s₁ ⁻¹ᵁ nvOpen L s₁).ι.base t, ?_⟩
  have h1 := congrArg (fun f => f.base t) hcomm
  simp only [Scheme.Hom.comp_base, TopCat.comp_app] at h1
  rw [h1]
  show (nvOpen L s₁).ι.base (g'.base t) = y
  rw [ht]
  rfl

theorem isReduced_stalk_of_isReduced_open {Y : Scheme.{u}} (T : Y.Opens) [IsReduced T.toScheme]
    (w : Y) (hw : w ∈ T) : IsReduced (Y.presheaf.stalk w) := by
  haveI := isReduced_stalk_of_isReduced T.toScheme (⟨w, hw⟩ : T.toScheme)
  haveI := IsOpenImmersion.instIsIsoCommRingCatStalkMap T.ι (⟨w, hw⟩ : T.toScheme)
  exact isReduced_of_injective (T.ι.stalkMap (⟨w, hw⟩ : T.toScheme)).hom
    (ConcreteCategory.bijective_of_isIso _).1

/-- A scheme `Y` over an irreducible scheme `S`, covered by integral opens `π⁻¹U`, whose
part `π⁻¹ D` over a nonempty open `D` is irreducible and surjects onto `D`, is integral. -/
theorem isIntegral_of_charts {Y S : Scheme.{u}} [IrreducibleSpace S] (π : Y ⟶ S) (D : S.Opens)
    (hD : (D : Set S).Nonempty) (hsurj : ∀ y ∈ D, ∃ w : Y, π.base w = y)
    (hirrW : IrreducibleSpace (π ⁻¹ᵁ D).toScheme)
    (hch : ∀ w : Y, ∃ U : S.Opens, π.base w ∈ U ∧ IsIntegral (π ⁻¹ᵁ U).toScheme) :
    IsIntegral Y := by
  obtain ⟨y₀, hy₀⟩ := hD
  obtain ⟨w₀, -⟩ := hsurj y₀ hy₀
  haveI : Nonempty Y := ⟨w₀⟩
  haveI : IsReduced Y := by
    haveI : ∀ w : Y, IsReduced (Y.presheaf.stalk w) := by
      intro w
      obtain ⟨U, hwU, hint⟩ := hch w
      haveI := hint
      haveI : IsReduced (π ⁻¹ᵁ U).toScheme := isReduced_of_isIntegral _
      exact isReduced_stalk_of_isReduced_open (π ⁻¹ᵁ U) w hwU
    exact isReduced_of_isReduced_stalk Y
  have hirrW' : IsIrreducible (Set.range (π ⁻¹ᵁ D).ι.base) := by
    rw [← Set.image_univ]
    exact (IrreducibleSpace.isIrreducible_univ _).image _ (Scheme.Hom.continuous _).continuousOn
  have hdense : Dense (Set.range (π ⁻¹ᵁ D).ι.base) := by
    rw [dense_iff_inter_open]
    intro O hO ⟨a, ha⟩
    obtain ⟨U, hwU, hint⟩ := hch a
    haveI := hint
    haveI : IrreducibleSpace (π ⁻¹ᵁ U).toScheme := inferInstance
    have haT : a ∈ π ⁻¹ᵁ U := hwU
    obtain ⟨y, hyU, hyD⟩ := open_inter_nonempty U.isOpen D.isOpen ⟨_, hwU⟩ ⟨y₀, hy₀⟩
    obtain ⟨w, hw⟩ := hsurj y hyD
    have hwT : w ∈ π ⁻¹ᵁ U := by show π.base w ∈ U; rw [hw]; exact hyU
    have hOT : IsOpen ((π ⁻¹ᵁ U).ι.base ⁻¹' O) := hO.preimage (Scheme.Hom.continuous _)
    have hrange : Set.range (π ⁻¹ᵁ D).ι.base = ((π ⁻¹ᵁ D : Y.Opens) : Set Y) :=
      Scheme.Opens.range_ι _
    have hW : IsOpen ((π ⁻¹ᵁ U).ι.base ⁻¹' (Set.range (π ⁻¹ᵁ D).ι.base)) := by
      rw [hrange]
      exact (π ⁻¹ᵁ D).isOpen.preimage (Scheme.Hom.continuous _)
    obtain ⟨t, ht1, ht2⟩ := open_inter_nonempty hOT hW ⟨⟨a, haT⟩, ha⟩ (by
      refine ⟨⟨w, hwT⟩, ?_⟩
      show w ∈ Set.range (π ⁻¹ᵁ D).ι.base
      rw [hrange]
      show π.base w ∈ D
      rw [hw]; exact hyD)
    exact ⟨(π ⁻¹ᵁ U).ι.base t, ht1, ht2⟩
  haveI : IrreducibleSpace Y := (irreducibleSpace_def Y).2 (by
    have := hirrW'.closure
    rwa [hdense.closure_eq] at this)
  exact isIntegral_of_irreducibleSpace_of_isReduced _

/-- **`Γ` is integral.**  `Γ` is the zero scheme of the section `s₀ + t s₁` of `pr₁^* L` on the
normal threefold `𝔸¹_S` (nonzerodivisor), hence Cohen–Macaulay (`S` is normal of dimension `2`,
so `S₂` and Cohen–Macaulay at closed points); over the open set `s₁ ≠ 0` it is the graph of
`-s₀/s₁`, so isomorphic to an open subset of `S` (`exists_isIso_graphZ_restrict`), hence reduced and
irreducible there; the rest of `Γ` lies over the finite base locus and is a union of lines
`{p} × 𝔸¹` of dimension `1 < 2`, while all components of the Cohen–Macaulay `Γ` have dimension `2`
(Krull).  So the open graph part is dense: `Γ` is reduced (CM + generically reduced) and
irreducible. -/
theorem graphZ_isIntegral (H : PencilHyp gS L s₀ s₁ r p V G J B) :
    IsIntegral (graphZ L s₀ s₁) := by
  haveI := H.isIntegral
  haveI := H.hS.irreducible
  obtain ⟨x₁, hx₁⟩ := exists_not_mem_zeroSetOf_s₁ H
  obtain ⟨g', hg', hcomm⟩ := exists_isIso_graphZ_restrict (L := L) (s₀ := s₀) (s₁ := s₁)
    (nvOpen L s₁) (fun x hx => mem_nvOpen.1 hx)
  haveI := hg'
  haveI : Nonempty (nvOpen L s₁) := ⟨⟨x₁, mem_nvOpen.2 hx₁⟩⟩
  haveI : IsIntegral (nvOpen L s₁).toScheme := isIntegral_of_isOpenImmersion (nvOpen L s₁).ι
  haveI : IsIntegral (graphToS L s₀ s₁ ⁻¹ᵁ nvOpen L s₁).toScheme := IsIntegral.of_isIso (inv g')
  exact isIntegral_of_charts (graphToS L s₀ s₁) (nvOpen L s₁) ⟨x₁, mem_nvOpen.2 hx₁⟩
    (fun y hy => exists_graph_pt_over (mem_nvOpen.1 hy)) inferInstance
    (fun w => by
      obtain ⟨U, hwU, hint⟩ := exists_chart_integral H ((graphToS L s₀ s₁).base w)
      exact ⟨U, hwU, hint⟩)

end KLOS.Lsim

end
