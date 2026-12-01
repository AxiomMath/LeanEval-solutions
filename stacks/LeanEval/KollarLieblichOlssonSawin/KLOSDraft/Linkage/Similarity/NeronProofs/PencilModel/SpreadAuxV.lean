module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.SpreadProj
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.SpreadAuxStalk
public import StacksFrontier.AlgebraicGeometry.NonvanishingPullback.GlobalSections
public import StacksFrontier.AlgebraicGeometry.NonvanishingSpelling.Trivialize
public import StacksFrontier.AlgebraicGeometry.Curves.LinearSystemScheme.CoordinateSections
public import StacksFrontier.AlgebraicGeometry.Divisors.ZeroSchemeFactorization
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.LayerAProofs.Sigma
public import StacksFrontier.AlgebraicGeometry.AmplePowers.Basic
public import StacksFrontier.AlgebraicGeometry.Morphisms.Differentials.AffineLine
public import StacksFrontier.AlgebraicGeometry.Chow.ZeroCyclesBertiniStalks
public import StacksFrontier.AlgebraicGeometry.Chow.TensorZeroScheme.ZeroSchemeVanishing

set_option maxSynthPendingDepth 3

/-!
# Helpers for `graphOver_range_subset_V` (the graph closure over the locus `s₁ ≠ 0`)

* a morphism `z : Z ⟶ 𝔸¹_S` factors through the graph closure `Γ` iff `z^*(s₀) + t_z z^*(s₁) = 0`
  (`factors_graphZ_iff`);
* over the open `{s₁ ≠ 0}` of `S`, the projection `Γ ⟶ S` is an isomorphism onto it
  (`exists_graph_iso`).
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite KLOS.Neron Stacks.SheafOfModules

universe u

namespace KLOS.Lsim

variable {S : Scheme.{u}} {L : S.Modules}
  [SheafOfModules.IsInvertible S.presheaf S.ringCatSheaf.2 L] {s₀ s₁ : Γ(L, ⊤)}

theorem resSec_eq_pullbackGlobalSections {W : Scheme.{u}} (f : W ⟶ S) (M : S.Modules)
    (s : Γ(M, ⊤)) : resSec f M s = pullbackGlobalSections f M s := by
  rw [pullbackGlobalSections_eq_unit]
  rfl

section Graph

open Stacks.LinearSystemScheme in
theorem graphSec_eq_coordSection :
    graphSec L s₀ s₁ = coordSection (lineToBase S) (𝟙 𝔸(PUnit.{u+1}; S)) L ![s₀, s₁]
      ![1, AffineSpace.coord S PUnit.unit] := by
  simp [graphSec, coordSection, Fin.sum_univ_two, resSec_eq_pullbackGlobalSections]

open Stacks.LinearSystemScheme in
theorem pullback_graphSec_eq_zero_iff {Z : Scheme.{u}} (z : Z ⟶ 𝔸(PUnit.{u+1}; S)) :
    pullbackGlobalSections z ((Scheme.Modules.pullback (lineToBase S)).obj L) (graphSec L s₀ s₁) = 0 ↔
      pullbackGlobalSections (z ≫ lineToBase S) L s₀ +
        z.appTop (AffineSpace.coord S PUnit.unit) • pullbackGlobalSections (z ≫ lineToBase S) L s₁ = 0 := by
  have h := coordSection_pullback z (lineToBase S) (𝟙 _) L ![s₀, s₁]
    ![1, AffineSpace.coord S PUnit.unit]
  rw [← graphSec_eq_coordSection] at h
  have h2 : coordSection (z ≫ lineToBase S) (z ≫ 𝟙 _) L ![s₀, s₁]
      ![1, AffineSpace.coord S PUnit.unit] =
      pullbackGlobalSections (z ≫ lineToBase S) L s₀ +
        z.appTop (AffineSpace.coord S PUnit.unit) • pullbackGlobalSections (z ≫ lineToBase S) L s₁ := by
    simp [coordSection, Fin.sum_univ_two]
  rw [← h2, ← h]
  exact (Stacks.Divisors.hom_app_eq_zero_iff_of_isIso
    ((Scheme.Modules.pullbackComp z (lineToBase S)).hom.app L) ⊤ _).symm

instance isInvertible_graphModule :
    AlgebraicGeometry.SheafOfModules.IsInvertible (𝔸(PUnit.{u+1}; S)).sheaf.obj
      (𝔸(PUnit.{u+1}; S)).ringCatSheaf.property
      ((Scheme.Modules.pullback (lineToBase S)).obj L) :=
  Stacks.AmpleBridge.isInvertible_ringedSpace _

/-- A morphism `z : Z ⟶ 𝔸¹_S` factors through the graph closure iff `z^*s₀ + t_z z^*s₁ = 0`. -/
theorem exists_factor_graphZ_iff {Z : Scheme.{u}} (z : Z ⟶ 𝔸(PUnit.{u+1}; S)) :
    (∃ g : Z ⟶ graphZ L s₀ s₁, g ≫
        (Stacks.Chow.zeroSchemeOfSection 𝔸(PUnit.{u+1}; S) _ (graphSec L s₀ s₁)).subschemeι = z) ↔
      pullbackGlobalSections (z ≫ lineToBase S) L s₀ +
        z.appTop (AffineSpace.coord S PUnit.unit) • pullbackGlobalSections (z ≫ lineToBase S) L s₁
          = 0 := by
  rw [← pullback_graphSec_eq_zero_iff]
  exact (Stacks.Divisors.pullbackSection_eq_zero_iff_factorsThrough_zeroScheme _ _ _ z).symm

end Graph

section Basis

variable {Z : Scheme.{u}} (h : Z ⟶ S)

/-- If `s₁` vanishes nowhere on the image of `h : Z ⟶ S`, then `h^* s₁` is a basis of the line
bundle `h^* L` over `Z`. -/
theorem bijective_smul_pullbackGlobalSections (t : Γ(L, ⊤)) (hh : ∀ z, h.base z ∉ zeroSetOf L t) :
    Function.Bijective (fun a : Γ(Z, ⊤) => a • pullbackGlobalSections h L t) := by
  have hW : (⊤ : Z.Opens) ≤ Stacks.NonvanishingOpen.nonvanishingOpen Z
      ((Scheme.Modules.pullback h).obj L) (pullbackGlobalSections h L t) := by
    intro z _
    have h1 : h.base z ∈ Stacks.Ample.nonvanishingLocus L t := by
      by_contra hc
      exact hh z hc
    have := (Stacks.NonvanishingPullback.preimage_nonvanishingLocus_pullbackGlobalSections h L t)
    have h2 : z ∈ h.base ⁻¹' Stacks.Ample.nonvanishingLocus L t := h1
    rw [this] at h2
    exact h2
  have := Stacks.NonvanishingSpelling.bijective_smul Z ((Scheme.Modules.pullback h).obj L)
    (pullbackGlobalSections h L t) hW
  simpa using this

end Basis

section Iso

variable (L s₀ s₁)

/-- The closed immersion `Γ ⟶ 𝔸¹_S`. -/
abbrev graphIotaV : graphZ L s₀ s₁ ⟶ 𝔸(PUnit.{u+1}; S) :=
  (Stacks.Chow.zeroSchemeOfSection 𝔸(PUnit.{u+1}; S) _ (graphSec L s₀ s₁)).subschemeι

theorem graphToS_eq : graphToS L s₀ s₁ = graphIotaV L s₀ s₁ ≫ lineToBase S := rfl

variable {L s₀ s₁}

/-- Two morphisms into `𝔸¹_S` which factor through `Γ` and agree over `S`, at points where `s₁`
does not vanish, are equal. -/
theorem eq_of_factor_graphZ {Z : Scheme.{u}} (z z' : Z ⟶ 𝔸(PUnit.{u+1}; S))
    (hz : ∃ g : Z ⟶ graphZ L s₀ s₁, g ≫ graphIotaV L s₀ s₁ = z)
    (hz' : ∃ g : Z ⟶ graphZ L s₀ s₁, g ≫ graphIotaV L s₀ s₁ = z')
    (hπ : z ≫ lineToBase S = z' ≫ lineToBase S)
    (hh : ∀ x, (z ≫ lineToBase S).base x ∉ zeroSetOf L s₁) : z = z' := by
  have h1 := (exists_factor_graphZ_iff (s₀ := s₀) (s₁ := s₁) z).1 hz
  have h2 := (exists_factor_graphZ_iff (s₀ := s₀) (s₁ := s₁) z').1 hz'
  rw [← hπ] at h2
  have hb := bijective_smul_pullbackGlobalSections (L := L) (z ≫ lineToBase S) s₁ hh
  refine AffineSpace.hom_ext hπ fun i => ?_
  obtain rfl : i = PUnit.unit := rfl
  have h3 : (z.appTop (AffineSpace.coord S PUnit.unit)) • pullbackGlobalSections (z ≫ lineToBase S) L s₁ =
      (z'.appTop (AffineSpace.coord S PUnit.unit)) • pullbackGlobalSections (z ≫ lineToBase S) L s₁ := by
    have := h1.trans h2.symm
    exact add_left_cancel this
  exact hb.injective h3

/-- Over the open `U ⊆ S` where `s₁` does not vanish, the projection `Γ ⟶ S` is an isomorphism
onto `U`. -/
theorem exists_isIso_graphZ_restrict (U : S.Opens) (hU : ∀ x ∈ U, x ∉ zeroSetOf L s₁) :
    ∃ g' : (graphToS L s₀ s₁ ⁻¹ᵁ U).toScheme ⟶ U.toScheme, IsIso g' ∧
      (graphToS L s₀ s₁ ⁻¹ᵁ U).ι ≫ graphToS L s₀ s₁ = g' ≫ U.ι := by
  have hUι : ∀ z : U.toScheme, U.ι.base z ∉ zeroSetOf L s₁ := fun z => hU _ z.2
  obtain ⟨c, hc⟩ := (bijective_smul_pullbackGlobalSections (L := L) U.ι s₁ hUι).2
    (pullbackGlobalSections U.ι L s₀)
  let σ₀ : U.toScheme ⟶ 𝔸(PUnit.{u+1}; S) := AffineSpace.homOfVector U.ι (fun _ => -c)
  have hσ₀π : σ₀ ≫ lineToBase S = U.ι := AffineSpace.homOfVector_over _ _
  have hσ₀c : σ₀.appTop (AffineSpace.coord S PUnit.unit) = -c :=
    AffineSpace.homOfVector_appTop_coord _ _ _
  obtain ⟨sg, hsg⟩ : ∃ g : U.toScheme ⟶ graphZ L s₀ s₁, g ≫ graphIotaV L s₀ s₁ = σ₀ := by
    have hc' : c • pullbackGlobalSections U.ι L s₁ = pullbackGlobalSections U.ι L s₀ := hc
    rw [exists_factor_graphZ_iff, hσ₀c, hσ₀π, neg_smul, hc']
    exact add_neg_cancel _
  have hsgπ : sg ≫ graphToS L s₀ s₁ = U.ι := by
    rw [graphToS_eq, ← Category.assoc, hsg, hσ₀π]
  set T := graphToS L s₀ s₁ ⁻¹ᵁ U with hT
  have hTU : ∀ t : T.toScheme, (T.ι ≫ graphToS L s₀ s₁).base t ∈ U := fun t => t.2
  let g' : T.toScheme ⟶ U.toScheme :=
    IsOpenImmersion.lift U.ι (T.ι ≫ graphToS L s₀ s₁) (by
      rintro _ ⟨t, rfl⟩
      rw [Scheme.Opens.range_ι]
      exact hTU t)
  have hg' : g' ≫ U.ι = T.ι ≫ graphToS L s₀ s₁ := IsOpenImmersion.lift_fac _ _ _
  let sg' : U.toScheme ⟶ T.toScheme :=
    IsOpenImmersion.lift T.ι sg (by
      rintro _ ⟨u, rfl⟩
      rw [Scheme.Opens.range_ι]
      show (graphToS L s₀ s₁).base (sg.base u) ∈ U
      rw [show (graphToS L s₀ s₁).base (sg.base u) = (sg ≫ graphToS L s₀ s₁).base u from rfl,
        hsgπ]
      exact u.2)
  have hsg' : sg' ≫ T.ι = sg := IsOpenImmersion.lift_fac _ _ _
  refine ⟨g', ⟨sg', ?_, ?_⟩, hg'.symm⟩
  · -- g' ≫ sg' = 𝟙
    rw [← cancel_mono T.ι, Category.assoc, hsg', Category.id_comp,
      ← cancel_mono (graphIotaV L s₀ s₁)]
    refine eq_of_factor_graphZ (L := L) (s₀ := s₀) (s₁ := s₁) _ _ ⟨g' ≫ sg, by simp⟩
      ⟨T.ι, rfl⟩ ?_ ?_
    · simp only [Category.assoc, hsg, hσ₀π, hg', ← graphToS_eq]
    · intro x
      simp only [Category.assoc, hsg, hσ₀π]
      exact hUι (g'.base x)
  · -- sg' ≫ g' = 𝟙
    rw [← cancel_mono U.ι, Category.assoc, hg', ← Category.assoc, hsg', Category.id_comp,
      hsgπ]

/-- Over the open `U ⊆ S` where `s₁` does not vanish, the stalk maps of `Γ ⟶ S` are isomorphisms. -/
theorem isIso_stalkMap_graphToS (U : S.Opens) (hU : ∀ x ∈ U, x ∉ zeroSetOf L s₁)
    (w : graphZ L s₀ s₁) (hw : (graphToS L s₀ s₁).base w ∈ U) :
    IsIso ((graphToS L s₀ s₁).stalkMap w) := by
  obtain ⟨g', hg', hcomm⟩ := exists_isIso_graphZ_restrict (L := L) (s₀ := s₀) (s₁ := s₁) U hU
  exact isIso_stalkMap_of_restrict_iso _ U g' hcomm w hw

/-- A point of `Γ` over a point where `s₁` vanishes lies over a point where `s₀` vanishes. -/
theorem graphToS_mem_zeroSetOf_zero (w : graphZ L s₀ s₁)
    (h1 : (graphToS L s₀ s₁).base w ∈ zeroSetOf L s₁) :
    (graphToS L s₀ s₁).base w ∈ zeroSetOf L s₀ := by
  have hfac := (exists_factor_graphZ_iff (s₀ := s₀) (s₁ := s₁) (graphIotaV L s₀ s₁)).1
    ⟨𝟙 _, Category.id_comp _⟩
  set t := (graphIotaV L s₀ s₁).appTop (AffineSpace.coord S PUnit.unit) with ht
  have hs : pullbackGlobalSections (graphIotaV L s₀ s₁ ≫ lineToBase S) L s₀ =
      (-t) • pullbackGlobalSections (graphIotaV L s₀ s₁ ≫ lineToBase S) L s₁ := by
    rw [neg_smul]
    exact eq_neg_of_add_eq_zero_left hfac
  intro hx0
  apply h1
  have e0 := Stacks.NonvanishingPullback.preimage_nonvanishingLocus_pullbackGlobalSections
    (graphIotaV L s₀ s₁ ≫ lineToBase S) L s₀
  have e1 := Stacks.NonvanishingPullback.preimage_nonvanishingLocus_pullbackGlobalSections
    (graphIotaV L s₀ s₁ ≫ lineToBase S) L s₁
  have hw0 : w ∈ Stacks.Ample.nonvanishingLocus ((Scheme.Modules.pullback
      (graphIotaV L s₀ s₁ ≫ lineToBase S)).obj L)
      (pullbackGlobalSections (graphIotaV L s₀ s₁ ≫ lineToBase S) L s₀) := by
    rw [← e0]
    exact hx0
  rw [hs] at hw0
  have hw1 := Stacks.Ample.nonvanishingLocus_smul_subset _ _ _ hw0
  rw [← e1] at hw1
  exact hw1

end Iso

section Main

variable {K : Type u} [Field K] {gS : S ⟶ Spec (.of K)}
  {r : ℕ} {p : Fin r → S} {V : S.Opens} {G : Set K}
  {J : Type} [Fintype J] {B : J → CodimOne S}

/-- Base points lie in the member `C_u`. -/
theorem zeroSetOf_inter_subset_pencil (u : K) :
    zeroSetOf L s₀ ∩ zeroSetOf L s₁ ⊆ Set.range (pencilZ L s₀ s₁ u gS).subschemeι := by
  rintro x ⟨h0, h1⟩
  have hx : x ∈ zeroSetOf L (pencilSec L s₀ s₁ u gS) := by
    intro hx
    unfold pencilSec at hx
    rcases Stacks.Ample.nonvanishingLocus_add_subset L s₀ _ hx with h | h
    · exact h0 h
    · exact h1 (Stacks.Ample.nonvanishingLocus_smul_subset L _ s₁ h)
  rw [zeroSetOf_eq_supportSet'] at hx
  rw [Scheme.IdealSheafData.range_subschemeι]
  exact hx

/-- **Base points** lie in the regular locus `V`. -/
theorem mem_V_of_mem_base (H : PencilHyp gS L s₀ s₁ r p V G J B) {x : S}
    (hx0 : x ∈ zeroSetOf L s₀) (hx1 : x ∈ zeroSetOf L s₁) : x ∈ V := by
  haveI := H.hS.charZero
  obtain ⟨u, hu⟩ : G.Nonempty := by
    by_contra hG
    rw [Set.not_nonempty_iff_eq_empty] at hG
    have := H.hGcof
    rw [hG, Set.compl_empty] at this
    haveI := Set.finite_univ_iff.1 this
    exact not_finite K
  exact (H.hG u hu).2.2.2 (zeroSetOf_inter_subset_pencil u ⟨hx0, hx1⟩)

/-- **The projection of the graph closure over a smooth locus lands in the regular locus.** -/
theorem graphOver_range_subset_V_aux (H : PencilHyp gS L s₀ s₁ r p V G J B)
    (Ω : (Line K).Opens) (hΩ : SmoothOver 1 (graphToLine L s₀ s₁ gS) Ω)
    (w : graphOver L s₀ s₁ gS Ω) :
    graphOverToS L s₀ s₁ gS Ω w ∈ V := by
  set w' : graphZ L s₀ s₁ := (graphToLine L s₀ s₁ gS ⁻¹ᵁ Ω).ι w with hw'
  have hx : graphOverToS L s₀ s₁ gS Ω w = (graphToS L s₀ s₁).base w' := rfl
  rw [hx]
  by_cases h1 : (graphToS L s₀ s₁).base w' ∈ zeroSetOf L s₁
  · exact mem_V_of_mem_base H (graphToS_mem_zeroSetOf_zero w' h1) h1
  · -- regularity of the stalk of `W` at `w`
    haveI : SmoothOfRelativeDimension 1 (graphOverToLine L s₀ s₁ gS Ω) := hΩ
    haveI : Smooth (graphOverToLine L s₀ s₁ gS Ω) :=
      SmoothOfRelativeDimension.smooth (n := 1) (f := graphOverToLine L s₀ s₁ gS Ω)
    haveI : Smooth (Line.toSpec K) :=
      (AlgebraicGeometry.AffineSpace.smoothOfRelativeDimension_line (Spec (.of K))).smooth
    haveI : Smooth (graphOverToLine L s₀ s₁ gS Ω ≫ Line.toSpec K) := inferInstance
    have hregW := Stacks.Chow.isRegularLocalRing_stalk_of_smooth
      (graphOverToLine L s₀ s₁ gS Ω ≫ Line.toSpec K) w
    have hregΓ : IsRegularLocalRing ((graphZ L s₀ s₁).presheaf.stalk w') :=
      isRegularLocalRing_stalk_of_opens (graphToLine L s₀ s₁ gS ⁻¹ᵁ Ω) w hregW
    -- the stalk map of `Γ ⟶ S` at `w'` is an isomorphism
    have hU : ∀ y ∈ Stacks.NonvanishingOpen.nonvanishingOpen S L s₁, y ∉ zeroSetOf L s₁ :=
      fun y hy hy' => hy' hy
    haveI := isIso_stalkMap_graphToS (L := L) (s₀ := s₀) (s₁ := s₁)
      (Stacks.NonvanishingOpen.nonvanishingOpen S L s₁) hU w' (Classical.not_not.1 h1)
    have hregS := isRegularLocalRing_stalk_of_isIso_stalkMap (graphToS L s₀ s₁) w' hregΓ
    have : (graphToS L s₀ s₁).base w' ∈ (V : Set S) := by
      rw [H.hV]
      exact hregS
    exact this

end Main

end KLOS.Lsim

end
