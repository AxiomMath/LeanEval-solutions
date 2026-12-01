module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Defs
public import StacksFrontier.AlgebraicGeometry.Curves.InseparableGenusChangeProjection

set_option maxSynthPendingDepth 3

/-!
# Affine charts of a family of curves over `ℙ¹`

For a `Setting` (a smooth projective family `π : T → U` over an open `U ⊆ ℙ¹_k`), constructs an
affine chart `U ⊇ Spec k[X]_f` (`exists_chart_of_setting`), compatible with the standard
affine line chart of `ℙ¹` (`toSpec_eq_projToSpecCoeff`). `Chart.IsRestr` expresses that one
chart is a restriction of another. Used for the base of the Lang–Néron descent
(see BLUEPRINT-LangNeron.md).

## Main results
* `KLOS.Neron.Spec.toSpec_eq_projToSpecCoeff` : the map `ℙ¹ → Spec k[X]` agrees with the
  Stacks polynomial chart.
* `KLOS.Neron.Spec.exists_chart_of_setting_std` : a chart exists for the standard setting.
* `KLOS.Neron.Spec.exists_chart_of_setting` : a chart exists for any `Setting`.
* `KLOS.Neron.Spec.Chart.IsRestr` : chart restriction, with `refl`, `std`, `trans`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Polynomial

universe u

namespace KLOS.Neron.Spec

variable {k : Type u} [Field k]

attribute [local instance] MvPolynomial.gradedAlgebra

theorem toSpec_eq_projToSpecCoeff :
    P1.toSpec k = Stacks.AlgebraicGeometry.ProjPolyChart.projToSpecCoeff k 1 := by
  unfold P1.toSpec KLOS.LeanEvalDefs.projToSpec
    Stacks.AlgebraicGeometry.ProjPolyChart.projToSpecCoeff
  congr 2
  refine congrArg CommRingCat.ofHom (RingHom.ext fun r => ?_)
  have h := GradedRing.projZeroRingHom'_apply_coe
    (Stacks.AlgebraicGeometry.ProjPolyChart.polyGrading k 1)
    (algebraMap k (MvPolynomial.homogeneousSubmodule (Fin 2) k 0) r)
  rw [SetLike.GradeZero.coe_algebraMap] at h
  exact h.symm


theorem lineChart_comp (k : Type u) [Field k] :
    Stacks.Curves.InseparableGenus.lineChart k ≫ P1.toSpec k =
      Spec.map (CommRingCat.ofHom (algebraMap k k[X])) := by
  rw [toSpec_eq_projToSpecCoeff]
  unfold Stacks.Curves.InseparableGenus.lineChart Stacks.Curves.InseparableGenus.lineChartIso
  rw [Category.assoc, Stacks.AlgebraicGeometry.ProjBaseChange.awayι_comp_projToSpecCoeff]
  erw [← Spec.map_comp]
  congr 1
  refine congrArg CommRingCat.ofHom (RingHom.ext fun r => ?_)
  have h : Stacks.Curves.InseparableGenus.lineChartRingEquiv k (Polynomial.C r) =
      Stacks.AlgebraicGeometry.ProjPolyChart.coeffToAway k 1 0 r := by
    unfold Stacks.Curves.InseparableGenus.lineChartRingEquiv
    simp only [RingEquiv.trans_apply]
    have e1 : (MvPolynomial.uniqueAlgEquiv k (Fin 1)).toRingEquiv.symm (Polynomial.C r) =
        MvPolynomial.C r := (MvPolynomial.uniqueAlgEquiv k (Fin 1)).symm.commutes r
    rw [e1]
    simp [Stacks.ProjectiveChart.chartRingEquiv, Stacks.ProjectiveChart.chartRingEquivDeg0,
      Stacks.ProjectiveChart.chartHom]
    have e2 : (Stacks.ProjectiveChart.degreeZeroEquiv k 1).symm r =
        algebraMap k (Stacks.ProjectiveChart.Deg0 k 1) r := Subtype.ext rfl
    rw [e2]
    rfl
  change (Stacks.Curves.InseparableGenus.lineChartRingEquiv k).symm
    (Stacks.AlgebraicGeometry.ProjPolyChart.coeffToAway k 1 0 r) = algebraMap k k[X] r
  rw [← h, RingEquiv.symm_apply_apply]
  rfl

variable {U T : Scheme.{u}} {j : U ⟶ P1 k} {π : T ⟶ U}

/-- A chart of `U` which is *standard*: its composite with `j` is the restriction of the standard
line chart `Stacks.Curves.InseparableGenus.lineChart k : Spec k[X] ⟶ ℙ¹` to `D(f)`. -/
theorem exists_chart_of_setting_std (h : Setting k U T j π) :
    ∃ (f : k[X]) (_ : f ≠ 0) (c : Chart (j ≫ P1.toSpec k) f),
      c.ι ≫ j = Spec.map (CommRingCat.ofHom (algebraMap k[X] (Localization.Away f))) ≫
        Stacks.Curves.InseparableGenus.lineChart k := by
  haveI := h.isOpenImmersion
  haveI := h.nonempty
  set g := Stacks.Curves.InseparableGenus.lineChart k with hg
  have hdense : Dense (Set.range g.base) := g.denseRange
  obtain ⟨y, hyj, ⟨z, hz⟩⟩ := hdense.inter_open_nonempty (Set.range j.base) j.isOpenEmbedding.isOpen_range
    (Set.range_nonempty _)
  let V : (Spec (CommRingCat.of k[X])).Opens := g ⁻¹ᵁ j.opensRange
  have hzV : z ∈ V := by
    show g.base z ∈ j.opensRange
    rw [hz]; exact hyj
  obtain ⟨_, ⟨f, rfl⟩, hzf, hfV⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hzV V.isOpen
  have hf : f ≠ 0 := by
    rintro rfl
    have hzf' : z ∈ (PrimeSpectrum.basicOpen (0 : k[X]) : Set (PrimeSpectrum k[X])) := hzf
    have h0 : (PrimeSpectrum.basicOpen (0 : k[X]) : Set (PrimeSpectrum k[X])) = ∅ := by simp
    rw [h0] at hzf'
    exact hzf'
  let a : Spec (CommRingCat.of (Localization.Away f)) ⟶ Spec (CommRingCat.of k[X]) :=
    Spec.map (CommRingCat.ofHom (algebraMap k[X] (Localization.Away f)))
  have hrange : Set.range (a ≫ g).base ⊆ Set.range j.base := by
    rintro _ ⟨x, rfl⟩
    have hx : a.base x ∈ (Spec.map (CommRingCat.ofHom
        (algebraMap k[X] (Localization.Away f)))).opensRange := ⟨x, rfl⟩
    rw [Scheme.Hom.opensRange_localizationAway (R := CommRingCat.of k[X]) f] at hx
    have : a.base x ∈ (PrimeSpectrum.basicOpen f : Set (PrimeSpectrum k[X])) := hx
    exact hfV this
  let ι' := IsOpenImmersion.lift j (a ≫ g) hrange
  have hι' : ι' ≫ j = a ≫ g := IsOpenImmersion.lift_fac j (a ≫ g) hrange
  haveI : IsOpenImmersion (ι' ≫ j) := by rw [hι']; infer_instance
  haveI : IsOpenImmersion ι' := IsOpenImmersion.of_comp ι' j
  refine ⟨f, hf, ⟨ι', ?_⟩, hι'⟩
  rw [← Category.assoc, hι', Category.assoc, hg, lineChart_comp]
  change Spec.map (CommRingCat.ofHom (algebraMap k[X] (Localization.Away f))) ≫
    Spec.map (CommRingCat.ofHom (algebraMap k k[X])) = _
  rw [← Spec.map_comp]
  congr 1

/-- `c'` is a restriction of the chart `c` along a `k[X]`-algebra map `g : k[X]_f → k[X]_{f'}`. -/
def Chart.IsRestr {U : Scheme.{u}} {p : U ⟶ Spec (CommRingCat.of k)} {f f' : k[X]}
    (c : Chart p f) (c' : Chart p f') : Prop :=
  ∃ g : Localization.Away f →+* Localization.Away f',
    g.comp (algebraMap k[X] (Localization.Away f)) = algebraMap k[X] (Localization.Away f') ∧
    c'.ι = Spec.map (CommRingCat.ofHom g) ≫ c.ι

theorem Chart.IsRestr.refl {U : Scheme.{u}} {p : U ⟶ Spec (CommRingCat.of k)} {f : k[X]}
    (c : Chart p f) : c.IsRestr c :=
  ⟨RingHom.id _, RingHom.id_comp _, by simp⟩

/-- Standardness of a chart (`c.ι ≫ j` is a restriction of a fixed `θ : 𝔸¹ ⟶ ℙ¹`) is inherited by
restrictions. -/
theorem Chart.IsRestr.std {U V : Scheme.{u}} {p : U ⟶ Spec (CommRingCat.of k)} {f f' : k[X]}
    {c : Chart p f} {c' : Chart p f'} (hc : c.IsRestr c') {j : U ⟶ V}
    {θ : Spec (CommRingCat.of k[X]) ⟶ V}
    (h : c.ι ≫ j = Spec.map (CommRingCat.ofHom (algebraMap k[X] (Localization.Away f))) ≫ θ) :
    c'.ι ≫ j = Spec.map (CommRingCat.ofHom (algebraMap k[X] (Localization.Away f'))) ≫ θ := by
  obtain ⟨g, hg, hι⟩ := hc
  have e : CommRingCat.ofHom (algebraMap k[X] (Localization.Away f)) ≫ CommRingCat.ofHom g =
      CommRingCat.ofHom (algebraMap k[X] (Localization.Away f')) :=
    congrArg CommRingCat.ofHom hg
  rw [hι, Category.assoc, h, ← Category.assoc, ← Spec.map_comp, e]

theorem Chart.IsRestr.trans {U : Scheme.{u}} {p : U ⟶ Spec (CommRingCat.of k)} {f f' f'' : k[X]}
    {c : Chart p f} {c' : Chart p f'} {c'' : Chart p f''} (h1 : c.IsRestr c') (h2 : c'.IsRestr c'') :
    c.IsRestr c'' := by
  obtain ⟨g, hg, hι⟩ := h1
  obtain ⟨g', hg', hι'⟩ := h2
  refine ⟨g'.comp g, ?_, ?_⟩
  · rw [RingHom.comp_assoc, hg, hg']
  · rw [hι', hι, ← Category.assoc, ← Spec.map_comp]; rfl

theorem exists_chart_of_setting (h : Setting k U T j π) :
    ∃ f : k[X], f ≠ 0 ∧ Nonempty (Chart (j ≫ P1.toSpec k) f) := by
  obtain ⟨f, hf, c, _⟩ := exists_chart_of_setting_std h
  exact ⟨f, hf, ⟨c⟩⟩

end KLOS.Neron.Spec

end
