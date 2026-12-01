module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.KernelGraphRel
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Defs
public import StacksFrontier.AlgebraicGeometry.Divisors.ZeroSchemeNonvanishingLocus

set_option maxSynthPendingDepth 3

/-!
# Fibres of the graph map over rational points

For the graph map `φ_σ = graphMap σ f : X ∖ B ⟶ ℙᵐ_k` and a rational point `ratPtToPoint u` of `ℙᵐ`
with homogeneous coordinates `c` (`c j ≠ 0`): `φ_σ x = [c]` iff `c_j σ_i - c_i σ_j` vanishes at `x`
for all `i ≠ j`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace KLOS.Ji

section

attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local implicit_reducible] AlgebraicGeometry.projectiveSpaceAtUniverse

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)} {L : X.Modules}
  [SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L]
  [Stacks.Ample.IsInvertibleModule X L] {m : ℕ}


variable {X : Scheme.{u}} {k : Type u} [Field k] in
/-- The image of a scalar `c : k` in `Γ(X, 𝒪_X)` (same as `KLOS.Ji.bsc` of `KernelZero`, which is
not imported here to keep this file's import closure small). -/
abbrev bscA (f : X ⟶ Spec (.of k)) (c : k) : Γ(X, ⊤) := Stacks.Bertini.baseRingHom k f c

/-! ### Hom-ext into a chart of `ℙᵐ_ℤ` -/

open Stacks.ProjectiveFromSections Stacks.TwistPullbackPinned Stacks.SectionsToProjectiveSpace
  TopologicalSpace

theorem isIso_awayToSection' (n : ℕ) (i : Fin (n + 1)) :
    IsIso (AlgebraicGeometry.Proj.awayToSection (coordGrading.{u} n) (MvPolynomial.X i)) := by
  rw [← AlgebraicGeometry.Proj.basicOpenIsoAway_hom (coordGrading.{u} n) (MvPolynomial.X i)
    (X_mem_coordGrading_one i) Nat.one_pos]
  infer_instance

/-- Morphisms into the chart `D₊(T_j)` of `ℙᵐ_ℤ` are determined by their effect on sections. -/
theorem eq_of_appLE_chart' {W : Scheme.{u}} (j : Fin (m + 1)) (g₁ g₂ : W ⟶ projectiveSpaceAtUniverse.{u} m)
    (e₁ : (⊤ : W.Opens) ≤ g₁ ⁻¹ᵁ chartOpen m j) (e₂ : (⊤ : W.Opens) ≤ g₂ ⁻¹ᵁ chartOpen m j)
    (h : g₁.appLE (chartOpen m j) ⊤ e₁ = g₂.appLE (chartOpen m j) ⊤ e₂) : g₁ = g₂ := by
  have hc : g₁.resLE (chartOpen m j) ⊤ e₁ = g₂.resLE (chartOpen m j) ⊤ e₂ := by
    refine Stacks.ProjGlobalSectionsAppTop.ext_of_appTop_basicOpen (coordGrading.{u} m)
      Nat.one_pos (X_mem_coordGrading_one j) ?_
    simp only [Scheme.Hom.appTop]
    rw [Scheme.Hom.resLE_app_top, Scheme.Hom.resLE_app_top, h]
  have h1 := congrArg (fun c => c ≫ (chartOpen m j).ι) hc
  simp only [Scheme.Hom.resLE_comp_ι] at h1
  have : IsIso (Scheme.Opens.ι (⊤ : W.Opens)) := by
    rw [← Scheme.topIso_hom W]; infer_instance
  exact (cancel_epi _).mp h1

/-- **Two morphisms to `ℙᵐ_ℤ` landing in the chart `D₊(T_j)` with the same pullbacks of the
ratios `T_i / T_j` are equal.** -/
theorem eq_of_appLE_ratioFn {W : Scheme.{u}} (j : Fin (m + 1)) (g₁ g₂ : W ⟶ projectiveSpaceAtUniverse.{u} m)
    (e₁ : (⊤ : W.Opens) ≤ g₁ ⁻¹ᵁ chartOpen m j) (e₂ : (⊤ : W.Opens) ≤ g₂ ⁻¹ᵁ chartOpen m j)
    (h : ∀ i, g₁.appLE (chartOpen m j) ⊤ e₁ (ratioFn m j i) =
      g₂.appLE (chartOpen m j) ⊤ e₂ (ratioFn m j i)) : g₁ = g₂ := by
  have : IsIso (Proj.awayToSection (coordGrading.{u} m) (MvPolynomial.X j)) :=
    isIso_awayToSection' m j
  refine eq_of_appLE_chart' j g₁ g₂ e₁ e₂ ?_
  refine (cancel_epi (Proj.awayToSection (coordGrading.{u} m) (MvPolynomial.X j))).mp ?_
  refine CommRingCat.hom_ext (Stacks.ProjectiveSpaceModuli.away_ringHom_ext_coordFrac j fun i => ?_)
  exact h i

/-- **A point of `ℙᵐ_k` through a chart.**  If `s0` is a section of `ℙᵐ_k ⟶ Spec k` landing in the
chart `D₊(T_j)` with ratios `c_i / c_j`, then a morphism `w : T ⟶ ℙᵐ_k` equals `(w ≫ π) ≫ s0` iff it
lands in the chart with the same ratios. -/
theorem eq_comp_section_iff {T : Scheme.{u}} (s0 : Spec (.of k) ⟶ projectiveSpaceOver m (Spec (.of k)))
    (hs0 : s0 ≫ projectiveSpaceOver m (Spec (.of k)) ↘ Spec (.of k) = 𝟙 _)
    (j : Fin (m + 1)) (c : Fin (m + 1) → k)
    (hc : ∃ h : (⊤ : (Spec (.of k)).Opens) ≤
        (s0 ≫ projectiveSpaceOver.toIntegralAtUniverse m (Spec (.of k))) ⁻¹ᵁ chartOpen m j,
      ∀ i, (s0 ≫ projectiveSpaceOver.toIntegralAtUniverse m (Spec (.of k))).appLE (chartOpen m j) ⊤ h
          (ratioFn m j i) = (Scheme.ΓSpecIso (.of k)).inv (c i / c j))
    (w : T ⟶ projectiveSpaceOver m (Spec (.of k))) :
    w = (w ≫ projectiveSpaceOver m (Spec (.of k)) ↘ Spec (.of k)) ≫ s0 ↔
      ∃ h : (⊤ : T.Opens) ≤
          (w ≫ projectiveSpaceOver.toIntegralAtUniverse m (Spec (.of k))) ⁻¹ᵁ chartOpen m j,
        ∀ i, (w ≫ projectiveSpaceOver.toIntegralAtUniverse m (Spec (.of k))).appLE (chartOpen m j) ⊤ h
          (ratioFn m j i) = (w ≫ projectiveSpaceOver m (Spec (.of k)) ↘ Spec (.of k)).appTop
            ((Scheme.ΓSpecIso (.of k)).inv (c i / c j)) := by
  obtain ⟨h0, hr⟩ := hc
  set π := projectiveSpaceOver m (Spec (.of k)) ↘ Spec (.of k) with hπ
  set t := projectiveSpaceOver.toIntegralAtUniverse m (Spec (.of k)) with ht
  set ν := w ≫ π with hν
  have h2 : (⊤ : T.Opens) ≤ (ν ≫ (s0 ≫ t)) ⁻¹ᵁ chartOpen m j :=
    fun y _ => h0 (show ν.base y ∈ (⊤ : (Spec (.of k)).Opens) from trivial)
  have hR : ∀ i, (ν ≫ (s0 ≫ t)).appLE (chartOpen m j) ⊤ h2 (ratioFn m j i) =
      ν.appTop ((Scheme.ΓSpecIso (.of k)).inv (c i / c j)) := fun i => by
    have := ConcreteCategory.congr_hom
      (Scheme.Hom.appLE_comp_appLE ν (s0 ≫ t) (chartOpen m j) ⊤ ⊤ h0 le_top) (ratioFn m j i)
    have happ : ν.appLE ⊤ ⊤ (by simp) = ν.appTop := Scheme.Hom.appLE_eq_app ν
    rw [ConcreteCategory.comp_apply, hr i, happ] at this
    exact this.symm
  constructor
  · intro hw
    have e : w ≫ t = ν ≫ (s0 ≫ t) := by
      rw [← Category.assoc, ← hw]
    have h1 : (⊤ : T.Opens) ≤ (w ≫ t) ⁻¹ᵁ chartOpen m j := by rw [e]; exact h2
    refine ⟨h1, fun i => ?_⟩
    rw [appLE_congr_hom e _ _ h1 h2]
    exact hR i
  · rintro ⟨h1, hh⟩
    refine pullback.hom_ext ?_ ?_
    · have : s0 ≫ pullback.fst _ _ = 𝟙 _ := hs0
      show w ≫ pullback.fst _ _ = ((w ≫ π) ≫ s0) ≫ pullback.fst _ _
      rw [Category.assoc, this, Category.comp_id]
      rfl
    · show w ≫ t = ((w ≫ π) ≫ s0) ≫ t
      have e : ((w ≫ π) ≫ s0) ≫ t = ν ≫ (s0 ≫ t) := Category.assoc _ _ _
      refine eq_of_appLE_ratioFn j _ _ h1 (by rw [e]; exact h2) (fun i => ?_)
      rw [hh i, appLE_congr_hom e _ _ (by rw [e]; exact h2) h2, hR i]

/-- A morphism from the spectrum of a field to `ℙᵐ_k` through the point `s0` factors through `s0`. -/
theorem eq_comp_section_of_base_eq {K : Type u} [Field K]
    (s0 : Spec (.of k) ⟶ projectiveSpaceOver m (Spec (.of k)))
    (hs0 : s0 ≫ projectiveSpaceOver m (Spec (.of k)) ↘ Spec (.of k) = 𝟙 _)
    (w : Spec (.of K) ⟶ projectiveSpaceOver m (Spec (.of k)))
    (hw : w.base (default : Spec (.of K)) = s0.base (default : Spec (.of k))) :
    w = (w ≫ projectiveSpaceOver m (Spec (.of k)) ↘ Spec (.of k)) ≫ s0 := by
  set π := projectiveSpaceOver m (Spec (.of k)) ↘ Spec (.of k) with hπ
  haveI : Subsingleton (Spec (.of k)) := inferInstanceAs (Subsingleton (PrimeSpectrum k))
  haveI : IsClosedImmersion s0 := isClosedImmersion_of_comp_eq_id π s0 hs0
  haveI : IsClosedImmersion (pullback.fst w s0) := inferInstance
  have hne : Nonempty (pullback w s0 : Scheme.{u}) := by
    obtain ⟨z, -, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := w) (g := s0)
      (default : Spec (.of K)) (default : Spec (.of k)) hw
    exact ⟨z⟩
  haveI : Nonempty (⊤ : (pullback w s0 : Scheme.{u}).Opens) := ⟨⟨hne.some, trivial⟩⟩
  haveI : IsIso (pullback.fst w s0) := by
    refine IsClosedImmersion.isIso_of_injective_of_isAffine ?_
    intro x y hxy
    have hg : Function.Injective ((Scheme.ΓSpecIso (.of K)).inv ≫
        (pullback.fst w s0).appTop).hom := RingHom.injective _
    have := hg (a₁ := (Scheme.ΓSpecIso (.of K)).hom x) (a₂ := (Scheme.ΓSpecIso (.of K)).hom y)
      (by simpa using hxy)
    exact (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of K)).hom).1 this
  have hu : w = (inv (pullback.fst w s0) ≫ pullback.snd w s0) ≫ s0 := by
    rw [Category.assoc, ← pullback.condition, IsIso.inv_hom_id_assoc]
  have hu2 : inv (pullback.fst w s0) ≫ pullback.snd w s0 = w ≫ π := by
    conv_rhs => rw [hu]
    rw [Category.assoc, hs0, Category.comp_id]
  rw [hu2] at hu
  exact hu

/-- The pulled-back sections `σ_l|_U` on `U = X ∖ B`. -/
abbrev sU (σ : Fin (m + 1) → Γ(L, ⊤)) :
    Fin (m + 1) → Γ((Scheme.Modules.pullback (baseFreeOpen σ).ι).obj L, ⊤) :=
  fun l => pullbackGlobalSections (baseFreeOpen σ).ι L (σ l)

/-- **The graph map in the chart (data).**  The preimage of the chart `D₊(T_j)` under
`φ_σ` is `{σ_j ≠ 0}`, and `φ_σ^* (T_i / T_j)` is the ratio `σ_i / σ_j`. -/
theorem graphMap_chart_data (σ : Fin (m + 1) → Γ(L, ⊤)) (j : Fin (m + 1)) :
    ∃ (F2 : (graphMap σ f ≫ projectiveSpaceOver.toIntegralAtUniverse m (Spec (.of k))) ⁻¹ᵁ
        chartOpen m j = nvCover (sU σ) j)
      (F4 : nvCover (sU σ) j = (baseFreeOpen σ).ι ⁻¹ᵁ nvCover σ j),
      ∀ i, (graphMap σ f ≫ projectiveSpaceOver.toIntegralAtUniverse m (Spec (.of k))).appLE
          (chartOpen m j) (nvCover (sU σ) j) F2.ge (ratioFn m j i) =
        (baseFreeOpen σ).ι.appLE (nvCover σ j) (nvCover (sU σ) j) F4.le (ratio σ j i) := by
  set U := baseFreeOpen σ with hUdef
  have hs := generatesStalks_baseFreeOpen σ
  set s' := sU σ with hs'
  have hφ : graphMap σ f = toProjectiveSpaceOver s' hs (U.ι ≫ f) := rfl
  set gU : U.toScheme ⟶ projectiveSpaceAtUniverse.{u} m :=
    graphMap σ f ≫ projectiveSpaceOver.toIntegralAtUniverse m (Spec (.of k)) with hgU
  have F1 : ∀ k', (nvCover s' k').ι ≫ gU =
      toProjectiveSpaceAtUniverse (chartRatio s' k') (span_range_chartRatio s' k') := fun k' => by
    rw [hgU, hφ]
    exact ι_toProjectiveSpaceOver s' hs (U.ι ≫ f) k'
  have F2 : gU ⁻¹ᵁ chartOpen m j = nvCover s' j :=
    Stacks.AmpleImmersionReduction.preimage_standardChart s' hs (graphMap σ f) F1 j
  have F4 : nvCover s' j = U.ι ⁻¹ᵁ nvCover σ j :=
    Stacks.RatioPullback.nvOpen_pullbackGlobalSections U.ι L (σ j)
  refine ⟨F2, F4, fun i => ?_⟩
  have F3 : gU.appLE (chartOpen m j) (nvCover s' j) F2.ge (ratioFn m j i) = ratio s' j i :=
    appLE_coordFrac_chart s' gU j i (F1 j)
  have F5 : ratio s' j i = U.ι.appLE (nvCover σ j) (nvCover s' j) F4.le (ratio σ j i) := by
    have := Stacks.RatioPullback.resO_ratio_pullbackGlobalSections U.ι L σ j i
      (W := nvCover s' j) le_rfl F4.le
    refine Eq.trans ?_ this
    exact (Functor.map_id_apply _ _ _).symm
  exact F3.trans F5

theorem graphMap_chart_iff {T : Scheme.{u}} (σ : Fin (m + 1) → Γ(L, ⊤)) (j : Fin (m + 1))
    (a : T ⟶ (baseFreeOpen σ).toScheme) :
    (⊤ : T.Opens) ≤ (a ≫ graphMap σ f ≫ projectiveSpaceOver.toIntegralAtUniverse m (Spec (.of k)))
        ⁻¹ᵁ chartOpen m j ↔
      (⊤ : T.Opens) ≤ (a ≫ (baseFreeOpen σ).ι) ⁻¹ᵁ nvCover σ j := by
  obtain ⟨F2, F4, -⟩ := graphMap_chart_data (f := f) σ j
  have e1 : (a ≫ graphMap σ f ≫ projectiveSpaceOver.toIntegralAtUniverse m (Spec (.of k)))
      ⁻¹ᵁ chartOpen m j = a ⁻¹ᵁ ((graphMap σ f ≫
        projectiveSpaceOver.toIntegralAtUniverse m (Spec (.of k))) ⁻¹ᵁ chartOpen m j) := rfl
  have e2 : (a ≫ (baseFreeOpen σ).ι) ⁻¹ᵁ nvCover σ j =
      a ⁻¹ᵁ ((baseFreeOpen σ).ι ⁻¹ᵁ nvCover σ j) := rfl
  rw [e1, e2, F2, F4]

theorem graphMap_ratio_eq {T : Scheme.{u}} (σ : Fin (m + 1) → Γ(L, ⊤)) (j : Fin (m + 1))
    (a : T ⟶ (baseFreeOpen σ).toScheme)
    (h : (⊤ : T.Opens) ≤ (a ≫ graphMap σ f ≫ projectiveSpaceOver.toIntegralAtUniverse m (Spec (.of k)))
        ⁻¹ᵁ chartOpen m j)
    (h' : (⊤ : T.Opens) ≤ (a ≫ (baseFreeOpen σ).ι) ⁻¹ᵁ nvCover σ j) (i : Fin (m + 1)) :
    (a ≫ graphMap σ f ≫ projectiveSpaceOver.toIntegralAtUniverse m (Spec (.of k))).appLE
        (chartOpen m j) ⊤ h (ratioFn m j i) =
      (a ≫ (baseFreeOpen σ).ι).appLE (nvCover σ j) ⊤ h' (ratio σ j i) := by
  obtain ⟨F2, F4, hF⟩ := graphMap_chart_data (f := f) σ j
  have eB : (⊤ : T.Opens) ≤ a ⁻¹ᵁ nvCover (sU σ) j := by
    rw [← F2]; exact h
  have c1 := ConcreteCategory.congr_hom
    (Scheme.Hom.appLE_comp_appLE a (graphMap σ f ≫ projectiveSpaceOver.toIntegralAtUniverse m
      (Spec (.of k))) (chartOpen m j) (nvCover (sU σ) j) ⊤ F2.ge eB) (ratioFn m j i)
  have c2 := ConcreteCategory.congr_hom
    (Scheme.Hom.appLE_comp_appLE a (baseFreeOpen σ).ι (nvCover σ j) (nvCover (sU σ) j) ⊤ F4.le eB)
    (ratio σ j i)
  rw [ConcreteCategory.comp_apply] at c1 c2
  rw [← c1, hF i, c2]

theorem graphMap_comp_fst (σ : Fin (m + 1) → Γ(L, ⊤)) :
    graphMap σ f ≫ projectiveSpaceOver m (Spec (.of k)) ↘ Spec (.of k) = (baseFreeOpen σ).ι ≫ f :=
  Stacks.ProjectiveFromSections.toProjectiveSpaceOver_fst _ _ _

theorem zeroLocus_eq_compl_nonvanishing' (s : Γ(L, ⊤)) :
    KLOS.Bertini.zeroLocus L s = (Stacks.Ample.nonvanishingLocus L s)ᶜ := by
  ext x
  rw [Set.mem_compl_iff, mem_nonvanishingLocus_iff_notMem_supportSet_zeroScheme L s x, not_not]
  rfl

theorem basicOpen_bscA (f : X ⟶ Spec (.of k)) {c : k} (hc : c ≠ 0) :
    X.basicOpen (bscA f c) = ⊤ := by
  have : bscA f c = f.appTop ((Scheme.ΓSpecIso (.of k)).inv c) := rfl
  rw [this]
  exact Scheme.basicOpen_of_isUnit _
    (((isUnit_iff_ne_zero.2 hc).map (Scheme.ΓSpecIso (.of k)).inv.hom).map f.appTop.hom)

/-- If all members vanish at a point of `U`, then `σ_j` does not vanish there. -/
theorem mem_nvCover_of_members (σ : Fin (m + 1) → Γ(L, ⊤)) (j : Fin (m + 1)) (c : Fin (m + 1) → k)
    (hcj : c j ≠ 0) (x : X) (hxU : x ∈ baseFreeOpen σ)
    (h : ∀ i : Fin m, x ∈ KLOS.Bertini.zeroLocus L
        (bscA f (c j) • σ (j.succAbove i) - bscA f (c (j.succAbove i)) • σ j)) :
    x ∈ nvCover σ j := by
  classical
  have hU : ∃ l, x ∈ Stacks.Ample.nonvanishingLocus L (σ l) := by
    have hx : x ∉ baseLocus σ := hxU
    simp only [baseLocus, Set.mem_setOf_eq, not_forall] at hx
    obtain ⟨l, hl⟩ := hx
    exact ⟨l, (mem_nonvanishingLocus_iff_notMem_supportSet_zeroScheme L (σ l) x).2 hl⟩
  rw [Stacks.NonvanishingOpen.mem_nonvanishingOpen]
  by_contra hj
  obtain ⟨l, hl⟩ := hU
  by_cases hlj : l = j
  · subst hlj; exact hj hl
  · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hlj
    have hm : x ∉ Stacks.Ample.nonvanishingLocus L
        (bscA f (c j) • σ (j.succAbove i) - bscA f (c (j.succAbove i)) • σ j) := by
      have := h i
      rw [zeroLocus_eq_compl_nonvanishing'] at this
      exact this
    have e : bscA f (c j) • σ (j.succAbove i) =
        (bscA f (c j) • σ (j.succAbove i) - bscA f (c (j.succAbove i)) • σ j) +
          bscA f (c (j.succAbove i)) • σ j := (sub_add_cancel _ _).symm
    have h1 : x ∈ Stacks.Ample.nonvanishingLocus L (bscA f (c j) • σ (j.succAbove i)) := by
      rw [Stacks.Ample.nonvanishingLocus_smul, basicOpen_bscA f hcj]
      exact ⟨trivial, hl⟩
    rw [e] at h1
    rcases Stacks.Ample.nonvanishingLocus_add_subset L _ _ h1 with h2 | h2
    · exact hm h2
    · exact hj (Stacks.Ample.nonvanishingLocus_smul_subset L _ _ h2)

/-- Pulling back the relation `σ_i = (σ_i / σ_j) σ_j` along `a : Z ⟶ X` landing in `{σ_j ≠ 0}`. -/
theorem pullback_ratio_smul {Z : Scheme.{u}} (a : Z ⟶ X) (σ : Fin (m + 1) → Γ(L, ⊤))
    (j i : Fin (m + 1)) (h' : (⊤ : Z.Opens) ≤ a ⁻¹ᵁ nvCover σ j) :
    pullbackGlobalSections a L (σ i) =
      a.appLE (nvCover σ j) ⊤ h' (ratio σ j i) • pullbackGlobalSections a L (σ j) := by
  set T := nvCover σ j with hT
  have h1 := congrArg (pullbackSectionOn a L T) (ratio_smul σ j i)
  rw [pullbackSectionOn_smul, pullbackGlobalSections_res, pullbackGlobalSections_res] at h1
  have h2 := congrArg (resM (L := (Scheme.Modules.pullback a).obj L) h') h1
  rw [resM_smul] at h2
  have e1 := resM_resT (L := (Scheme.Modules.pullback a).obj L) h' (pullbackGlobalSections a L (σ i))
  have e2 := resM_resT (L := (Scheme.Modules.pullback a).obj L) h' (pullbackGlobalSections a L (σ j))
  have key : resT (⊤ : Z.Opens) (pullbackGlobalSections a L (σ i)) =
      resO h' (a.app T (ratio σ j i)) • resT (⊤ : Z.Opens) (pullbackGlobalSections a L (σ j)) := by
    rw [← e1, ← e2]
    exact h2.symm
  have hid : ∀ y : Γ((Scheme.Modules.pullback a).obj L, ⊤), resT (⊤ : Z.Opens) y = y :=
    fun y => Functor.map_id_apply _ _ _
  rw [hid, hid] at key
  exact key

theorem default_mem_basicOpen_iff {K : Type u} [Field K] (g : Γ(Spec (.of K), ⊤)) :
    (default : Spec (.of K)) ∈ (Spec (.of K)).basicOpen g ↔ g ≠ 0 := by
  rw [basicOpen_eq_of_affine']
  have key : ∀ x : PrimeSpectrum K,
      x ∈ PrimeSpectrum.basicOpen ((Scheme.ΓSpecIso (.of K)).hom g) ↔ g ≠ 0 := fun x => by
    rw [PrimeSpectrum.mem_basicOpen, Ideal.eq_bot_of_prime x.asIdeal, Ideal.mem_bot]
    refine not_congr ⟨fun h => ?_, fun h => by rw [h, map_zero]⟩
    exact (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of K)).hom).1
      (h.trans (map_zero _).symm)
  exact key _

/-- **Fibre condition over a point of the field `K`.**  For `a : Spec K ⟶ X` landing in
`{σ_j ≠ 0}`, `σ_i = r_i σ_j` on the fibre, and the member `c_j σ_i - c_i σ_j` vanishes at the image
point iff `r_i = c_i / c_j`. -/
theorem mem_zeroLocus_member_iff {K : Type u} [Field K] (σ : Fin (m + 1) → Γ(L, ⊤))
    (j i : Fin (m + 1)) (c : Fin (m + 1) → k) (hcj : c j ≠ 0)
    (a : Spec (.of K) ⟶ X) (h' : (⊤ : (Spec (.of K)).Opens) ≤ a ⁻¹ᵁ nvCover σ j) :
    a.base (default : Spec (.of K)) ∈ KLOS.Bertini.zeroLocus L
        (bscA f (c j) • σ i - bscA f (c i) • σ j) ↔
      a.appLE (nvCover σ j) ⊤ h' (ratio σ j i) =
        (a ≫ f).appTop ((Scheme.ΓSpecIso (.of k)).inv (c i / c j)) := by
  haveI := Stacks.InvertiblePullback.isInvertibleModule_pullback a L
  set N := (Scheme.Modules.pullback a).obj L with hN
  set r := a.appLE (nvCover σ j) ⊤ h' (ratio σ j i) with hr
  have hnv := fun s => Set.ext_iff.1
    (Stacks.NonvanishingPullback.preimage_nonvanishingLocus_pullbackGlobalSections a L s)
    (default : Spec (.of K))
  -- ring hom `E : k → Γ(Spec K, ⊤)`
  set E : k →+* Γ(Spec (.of K), ⊤) :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ (a ≫ f).appTop).hom with hE
  have hEc : ∀ c : k, a.appTop (bscA f c) = E c := fun c => rfl
  have hj : (default : Spec (.of K)) ∈ Stacks.Ample.nonvanishingLocus N
      (pullbackGlobalSections a L (σ j)) := by
    refine (hnv (σ j)).1 ?_
    have := h' (show (default : Spec (.of K)) ∈ (⊤ : (Spec (.of K)).Opens) from trivial)
    exact (Stacks.NonvanishingOpen.mem_nonvanishingOpen _ _ _ _).1
      (show a.base (default : Spec (.of K)) ∈ nvCover σ j from this)
  have hpb : pullbackGlobalSections a L (bscA f (c j) • σ i - bscA f (c i) • σ j) =
      (E (c j) * r - E (c i)) • pullbackGlobalSections a L (σ j) := by
    rw [map_sub (ConcreteCategory.hom (pullbackGlobalSections a L)) , 
      AlgebraicGeometry.SectionsEqualizer.pullbackGlobalSections_smul,
      AlgebraicGeometry.SectionsEqualizer.pullbackGlobalSections_smul, hEc, hEc,
      pullback_ratio_smul a σ j i h', smul_smul, sub_smul]
  have hz : a.base (default : Spec (.of K)) ∈ KLOS.Bertini.zeroLocus L
      (bscA f (c j) • σ i - bscA f (c i) • σ j) ↔ ¬ ((default : Spec (.of K)) ∈
        Stacks.Ample.nonvanishingLocus N
          (pullbackGlobalSections a L (bscA f (c j) • σ i - bscA f (c i) • σ j))) := by
    rw [zeroLocus_eq_compl_nonvanishing', Set.mem_compl_iff]
    exact not_congr (hnv _)
  rw [hz, hpb, Stacks.Ample.nonvanishingLocus_smul]
  have h2 : (default : Spec (.of K)) ∈ (↑((Spec (.of K)).basicOpen (E (c j) * r - E (c i))) ∩
      Stacks.Ample.nonvanishingLocus N (pullbackGlobalSections a L (σ j)) : Set (Spec (.of K))) ↔
      E (c j) * r - E (c i) ≠ 0 := by
    rw [Set.mem_inter_iff, and_iff_left hj]
    exact default_mem_basicOpen_iff _
  rw [h2, not_not]
  have hu : IsUnit (E (c j)) := (isUnit_iff_ne_zero.2 hcj).map E
  have hd : E (c i) = E (c j) * E (c i / c j) := by
    rw [← map_mul]; congr 1; field_simp
  rw [sub_eq_zero, hd]
  exact hu.mul_right_inj

/-- Reformulation of `a ≫ φ_σ = ν ≫ s0` for `a : Spec K ⟶ U`. -/
theorem fibre_key (σ : Fin (m + 1) → Γ(L, ⊤))
    (s0 : Spec (.of k) ⟶ projectiveSpaceOver m (Spec (.of k)))
    (hs0 : s0 ≫ projectiveSpaceOver m (Spec (.of k)) ↘ Spec (.of k) = 𝟙 _)
    (j : Fin (m + 1)) (c : Fin (m + 1) → k)
    (hc : ∃ h : (⊤ : (Spec (.of k)).Opens) ≤
        (s0 ≫ projectiveSpaceOver.toIntegralAtUniverse m (Spec (.of k))) ⁻¹ᵁ chartOpen m j,
      ∀ i, (s0 ≫ projectiveSpaceOver.toIntegralAtUniverse m (Spec (.of k))).appLE (chartOpen m j) ⊤ h
          (ratioFn m j i) = (Scheme.ΓSpecIso (.of k)).inv (c i / c j))
    {K : Type u} [Field K] (a : Spec (.of K) ⟶ (baseFreeOpen σ).toScheme) :
    a ≫ graphMap σ f = ((a ≫ graphMap σ f) ≫ projectiveSpaceOver m (Spec (.of k)) ↘ Spec (.of k)) ≫ s0 ↔
      ∃ h' : (⊤ : (Spec (.of K)).Opens) ≤ (a ≫ (baseFreeOpen σ).ι) ⁻¹ᵁ nvCover σ j,
        ∀ i, (a ≫ (baseFreeOpen σ).ι).appLE (nvCover σ j) ⊤ h' (ratio σ j i) =
          ((a ≫ (baseFreeOpen σ).ι) ≫ f).appTop ((Scheme.ΓSpecIso (.of k)).inv (c i / c j)) := by
  rw [eq_comp_section_iff s0 hs0 j c hc]
  have e1 : (a ≫ graphMap σ f) ≫ projectiveSpaceOver.toIntegralAtUniverse m (Spec (.of k)) =
      a ≫ graphMap σ f ≫ projectiveSpaceOver.toIntegralAtUniverse m (Spec (.of k)) :=
    Category.assoc _ _ _
  have e2 : (a ≫ graphMap σ f) ≫ projectiveSpaceOver m (Spec (.of k)) ↘ Spec (.of k) =
      (a ≫ (baseFreeOpen σ).ι) ≫ f := by
    rw [Category.assoc, graphMap_comp_fst, ← Category.assoc]
  constructor
  · rintro ⟨h, hh⟩
    have h1 : (⊤ : (Spec (.of K)).Opens) ≤ (a ≫ graphMap σ f ≫
        projectiveSpaceOver.toIntegralAtUniverse m (Spec (.of k))) ⁻¹ᵁ chartOpen m j := by
      rw [← e1]; exact h
    have h' := (graphMap_chart_iff (f := f) σ j a).1 h1
    refine ⟨h', fun i => ?_⟩
    have := hh i
    rw [appLE_congr_hom e1 _ _ h h1, graphMap_ratio_eq (f := f) σ j a h1 h' i, e2] at this
    exact this
  · rintro ⟨h', hh⟩
    have h1 := (graphMap_chart_iff (f := f) σ j a).2 h'
    have h : (⊤ : (Spec (.of K)).Opens) ≤ ((a ≫ graphMap σ f) ≫
        projectiveSpaceOver.toIntegralAtUniverse m (Spec (.of k))) ⁻¹ᵁ chartOpen m j := by
      rw [e1]; exact h1
    refine ⟨h, fun i => ?_⟩
    rw [appLE_congr_hom e1 _ _ h h1, graphMap_ratio_eq (f := f) σ j a h1 h' i, e2]
    exact hh i

/-- **Pointwise description of `φ_σ`-fibres, abstract version**: for a section `s0` of
`ℙᵐ_k ⟶ Spec k` through the chart `D₊(T_j)` with coordinates `c`. -/
theorem graphMap_apply_eq_iff_aux (σ : Fin (m + 1) → Γ(L, ⊤))
    (s0 : Spec (.of k) ⟶ projectiveSpaceOver m (Spec (.of k)))
    (hs0 : s0 ≫ projectiveSpaceOver m (Spec (.of k)) ↘ Spec (.of k) = 𝟙 _)
    (j : Fin (m + 1)) (c : Fin (m + 1) → k) (hcj : c j ≠ 0)
    (hc : ∃ h : (⊤ : (Spec (.of k)).Opens) ≤
        (s0 ≫ projectiveSpaceOver.toIntegralAtUniverse m (Spec (.of k))) ⁻¹ᵁ chartOpen m j,
      ∀ i, (s0 ≫ projectiveSpaceOver.toIntegralAtUniverse m (Spec (.of k))).appLE (chartOpen m j) ⊤ h
          (ratioFn m j i) = (Scheme.ΓSpecIso (.of k)).inv (c i / c j))
    (x : baseFreeOpen σ) :
    graphMap σ f x = s0.base (default : Spec (.of k)) ↔
      ∀ i : Fin m, x.1 ∈ KLOS.Bertini.zeroLocus L
        (bscA f (c j) • σ (j.succAbove i) - bscA f (c (j.succAbove i)) • σ j) := by
  classical
  obtain ⟨K, hK, a, hax⟩ : ∃ (K : Type u) (_ : Field K) (a : Spec (.of K) ⟶ (baseFreeOpen σ).toScheme),
      ∀ y, a.base y = x :=
    ⟨_, inferInstance, (baseFreeOpen σ).toScheme.fromSpecResidueField x,
      fun y => Scheme.fromSpecResidueField_apply _ _⟩
  have ha'x : ∀ y, (a ≫ (baseFreeOpen σ).ι).base y = x.1 := fun y => by
    show (baseFreeOpen σ).ι.base (a.base y) = x.1
    rw [hax]; rfl
  have hA : graphMap σ f x = s0.base (default : Spec (.of k)) ↔
      a ≫ graphMap σ f = ((a ≫ graphMap σ f) ≫ projectiveSpaceOver m (Spec (.of k)) ↘ Spec (.of k)) ≫ s0 := by
    constructor
    · intro h
      refine eq_comp_section_of_base_eq s0 hs0 _ ?_
      show (graphMap σ f).base (a.base default) = _
      rw [hax]
      exact h
    · intro h
      have h0 := congrArg (fun w => w.base (default : Spec (.of K))) h
      dsimp only at h0
      have h1 : (a ≫ graphMap σ f).base default = (graphMap σ f).base x := by
        show (graphMap σ f).base (a.base default) = _
        rw [hax]
      have h2 : (((a ≫ graphMap σ f) ≫ projectiveSpaceOver m (Spec (.of k)) ↘ Spec (.of k)) ≫
          s0).base default = s0.base default := by
        show s0.base (_) = _
        congr 1
        exact Subsingleton.elim _ _
      exact h1.symm.trans (h0.trans h2)
  rw [hA, fibre_key (f := f) σ s0 hs0 j c hc a]
  constructor
  · rintro ⟨h', hh⟩ i
    have := (mem_zeroLocus_member_iff (f := f) σ j (j.succAbove i) c hcj (a ≫ (baseFreeOpen σ).ι) h').2 (hh _)
    rwa [ha'x] at this
  · intro hz
    have hxj : x.1 ∈ nvCover σ j := mem_nvCover_of_members (f := f) σ j c hcj x.1 x.2 hz
    have h' : (⊤ : (Spec (.of K)).Opens) ≤ (a ≫ (baseFreeOpen σ).ι) ⁻¹ᵁ nvCover σ j :=
      fun y _ => by
        show (a ≫ (baseFreeOpen σ).ι).base y ∈ nvCover σ j
        rw [ha'x]; exact hxj
    refine ⟨h', fun i' => ?_⟩
    by_cases hij : i' = j
    · subst hij
      rw [ratio_self, div_self hcj]
      simp
    · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hij
      refine (mem_zeroLocus_member_iff (f := f) σ j (j.succAbove i) c hcj (a ≫ (baseFreeOpen σ).ι) h').1 ?_
      rw [ha'x]; exact hz i

end

end KLOS.Ji

end
