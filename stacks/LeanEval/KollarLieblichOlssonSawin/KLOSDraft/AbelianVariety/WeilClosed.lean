module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.WeilTransl
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.WeilPurity
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.ExtendCodim
public import StacksFrontier.AlgebraicGeometry.GroupScheme.OverField.AmpleSmoothIrreducible

set_option maxSynthPendingDepth 3

/-!
# Weil's extension theorem over an algebraically closed field (assembly)
-/

@[expose] public noncomputable section

open CategoryTheory Limits AlgebraicGeometry

open scoped MonObj

universe u

namespace KLOS.AV

section Maximal

variable {L : Type u} [Field L] {X A : Over (Spec (.of L))} [GrpObj A] [IsAbelianVariety L A]
  [IsSmoothVariety L X.hom]

instance : IsSeparated A.hom := inferInstance

theorem isSeparated_left : A.left.IsSeparated := by
  have : IsSeparated (A.left ↘ Spec (.of L)) := inferInstanceAs (IsSeparated A.hom)
  constructor
  rw [← terminal.comp_from A.hom]
  infer_instance

/-- A partial map equivalent to a partial map over `Spec L` is over `Spec L`. -/
theorem isOver_of_equiv {f g : X.left.PartialMap A.left} [f.IsOver (Spec (.of L))]
    (h : g.equiv f) : g.IsOver (Spec (.of L)) := by
  obtain ⟨W, hW, hWl, hWr, e⟩ := h
  have hf : f.hom ≫ A.hom = f.domain.ι ≫ X.hom := Scheme.PartialMap.isOver_iff.mp ‹_›
  have hdom : IsDominant (X.left.homOfLE hWl) := by
    have : IsDominant (X.left.homOfLE hWl ≫ g.domain.ι) := by
      rw [Scheme.homOfLE_ι, isDominant_iff]
      show Dense (Set.range W.ι)
      rw [Scheme.Opens.range_ι]; exact hW
    exact IsDominant.of_comp_of_isOpenImmersion _ g.domain.ι
  rw [Scheme.PartialMap.isOver_iff]
  show g.hom ≫ A.hom = g.domain.ι ≫ X.hom
  refine ext_of_isDominant_of_isSeparated (terminal.from (Spec (.of L))) (by simp)
    (X.left.homOfLE hWl) ?_
  simp only [Scheme.PartialMap.restrict_hom] at e
  rw [reassoc_of% e, hf, ← Category.assoc, ← Category.assoc, Scheme.homOfLE_ι, Scheme.homOfLE_ι]

theorem exists_maximal (f : X.left.PartialMap A.left) [f.IsOver (Spec (.of L))] :
    ∃ g : X.left.PartialMap A.left, g.IsOver (Spec (.of L)) ∧ g.equiv f ∧
      (∀ x : X.left, x ∉ (g.domain : Set X.left) → 2 ≤ ringKrullDim (X.left.presheaf.stalk x)) ∧
      ∀ (V : X.left.Opens) (h : (V : Scheme.{u}) ⟶ A.left), h ≫ A.hom = V.ι ≫ X.hom →
        X.left.homOfLE (inf_le_left : V ⊓ g.domain ≤ V) ≫ h =
          X.left.homOfLE (inf_le_right : V ⊓ g.domain ≤ g.domain) ≫ g.hom → V ≤ g.domain := by
  have := isSeparated_left (A := A)
  have hreg : IsRegular X.left := isRegular_of_smooth_over_field X.hom
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have : CompactSpace X.left := QuasiCompact.compactSpace_of_compactSpace X.hom
  have : IsNoetherian X.left := AlgebraicGeometry.IsNoetherian.mk
  have : IsProper (A.left ↘ Spec (.of L)) := inferInstanceAs (IsProper A.hom)
  set r := f.toRationalMap with hr
  set f₁ := r.toPartialMap with hf₁def
  have hf₁ : f₁.toRationalMap = r := Scheme.RationalMap.toRationalMap_toPartialMap r
  have hf₁f : f₁.equiv f := Scheme.PartialMap.toRationalMap_eq_iff.mp hf₁
  have : f₁.IsOver (Spec (.of L)) := isOver_of_equiv hf₁f
  obtain ⟨g, hfg, hgb, hres, hdim⟩ :=
    exists_extension_codim_two (S := Spec (.of L)) hreg f₁
  have hgf₁ : g.equiv f₁ := ⟨f₁.domain, f₁.dense_domain, hfg, le_rfl, by
    show X.left.homOfLE hfg ≫ g.hom = X.left.homOfLE (le_refl f₁.domain) ≫ f₁.hom
    simpa using hres⟩
  have hgr : g.toRationalMap = r := by
    rw [← hf₁]; exact Scheme.PartialMap.toRationalMap_eq_iff.mpr hgf₁
  have hgover : g.IsOver (Spec (.of L)) := Scheme.PartialMap.isOver_iff.mpr (by exact hgb)
  have hdomeq : g.domain = f₁.domain := by
    refine le_antisymm ?_ hfg
    have := Scheme.PartialMap.le_domain_toRationalMap g
    rw [hgr] at this
    exact this
  refine ⟨g, hgover, Scheme.PartialMap.toRationalMap_eq_iff.mp hgr, hdim, ?_⟩
  intro V h hb hag
  by_cases hV : (V : Set X.left).Nonempty
  · have hVd : Dense (V : Set X.left) := V.2.dense hV
    let h' : X.left.PartialMap A.left := ⟨V, hVd, h⟩
    have hgh : g.equiv h' := by
      refine ⟨V ⊓ g.domain, ?_, inf_le_right, inf_le_left, ?_⟩
      · rw [TopologicalSpace.Opens.coe_inf]; exact hVd.inter_of_isOpen_left g.dense_domain V.2
      · show X.left.homOfLE (inf_le_right : V ⊓ g.domain ≤ g.domain) ≫ g.hom =
          X.left.homOfLE (inf_le_left : V ⊓ g.domain ≤ V) ≫ h
        exact hag.symm
    have h1 : h'.toRationalMap = r := by
      rw [← hgr]; exact (Scheme.PartialMap.toRationalMap_eq_iff.mpr hgh).symm
    have h2 : V ≤ r.domain := by
      have := Scheme.PartialMap.le_domain_toRationalMap h'
      rw [h1] at this; exact this
    exact h2.trans hfg
  · rw [Set.not_nonempty_iff_eq_empty] at hV
    have : V = ⊥ := by ext x; simp [hV]
    rw [this]; exact bot_le

end Maximal

section Core

variable {L : Type u} [Field L] [IsAlgClosed L] {X A : Over (Spec (.of L))} [GrpObj A]
  [IsAbelianVariety L A] [IsSmoothVariety L X.hom] [GeometricallyIntegral X.hom]

instance : IsClosedImmersion (dδ X) := by
  show IsClosedImmersion (pullback.diagonal X.hom)
  infer_instance

/-- The core of Weil's theorem: a maximal partial map whose undefined points have codimension
`≥ 2` is defined everywhere. -/
theorem domain_eq_top (g : X.left.PartialMap A.left) (hgo : g.IsOver (Spec (.of L)))
    (hdim : ∀ x : X.left, x ∉ (g.domain : Set X.left) → 2 ≤ ringKrullDim (X.left.presheaf.stalk x))
    (hmax : ∀ (V : X.left.Opens) (h : (V : Scheme.{u}) ⟶ A.left), h ≫ A.hom = V.ι ≫ X.hom →
        X.left.homOfLE (inf_le_left : V ⊓ g.domain ≤ V) ≫ h =
          X.left.homOfLE (inf_le_right : V ⊓ g.domain ≤ g.domain) ≫ g.hom → V ≤ g.domain) :
    g.domain = ⊤ := by
  by_contra hne
  have hf₀ : g.hom ≫ A.hom = g.domain.ι ≫ X.hom := Scheme.PartialMap.isOver_iff.mp hgo
  have hC : IsClosed ((g.domain : Set X.left)ᶜ) := g.domain.2.isClosed_compl
  have hCne : ((g.domain : Set X.left)ᶜ).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at h
    exact hne (by ext x; simp [h])
  have : JacobsonSpace X.left := LocallyOfFiniteType.jacobsonSpace X.hom
  obtain ⟨z, hzC, hzcl⟩ : ∃ z, z ∈ ((g.domain : Set X.left)ᶜ) ∧ IsClosed ({z} : Set X.left) := by
    by_contra h
    push Not at h
    have hcl := JacobsonSpace.closure_inter_closedPoints hC
    have : ((g.domain : Set X.left)ᶜ ∩ closedPoints X.left) = ∅ := by
      ext z; simp only [Set.mem_inter_iff, mem_closedPoints_iff, Set.mem_empty_iff_false, iff_false,
        not_and]
      exact fun h1 h2 => h z h1 h2
    rw [this, closure_empty] at hcl
    obtain ⟨z, hz⟩ := hCne
    exact (hcl ▸ hz : z ∈ (∅ : Set X.left))
  have hzU : z ∉ g.domain := hzC
  set sz := pointOfClosedPoint X.hom z hzcl with hsz_def
  have hsz : sz ≫ X.hom = 𝟙 _ := pointOfClosedPoint_comp X.hom z hzcl
  have hsza : ∀ a, sz a = z := fun a => pointOfClosedPoint_apply X.hom z hzcl a
  have hUne : (g.domain : Set X.left).Nonempty := by
    obtain ⟨x⟩ : Nonempty X.left := inferInstance
    exact (dense_iff_inter_open.mp g.dense_domain) Set.univ isOpen_univ ⟨x, trivial⟩ |>.imp
      fun y hy => hy.2
  -- an affine open neighbourhood of the unit
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, -⟩ := A.left.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ (η[A].left (default : Spec (.of L)))) isOpen_univ
  have hVe : ∀ s : Spec (.of L), η[A].left s ∈ V := fun s => by
    rwa [Subsingleton.elim s default]
  obtain ⟨ρ, hρ⟩ := dexists_genRingMap (f₀ := g.hom) hf₀ hV hVe hUne
  have hall : ¬ ∀ r, ρ r ∈ localSubring (dP X) (dδ X z) := by
    intro hall
    obtain ⟨N, hzN, Ψ, hΨ, hag⟩ :=
      dexists_extension_of_mem_localSubring hf₀ hV hUne hρ (dδ X z) hall
    obtain ⟨V', hzV', g', hg'1, hg'2⟩ := dtranslate hf₀ g.dense_domain sz hsz default N
      (by rw [hsza]; exact hzN) Ψ hΨ hag
    exact hzU (hmax V' g' hg'1 hg'2 (by rwa [hsza] at hzV'))
  push Not at hall
  obtain ⟨r, hr⟩ := hall
  have : IsNoetherian X.left := by
    have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
    have : CompactSpace X.left := QuasiCompact.compactSpace_of_compactSpace X.hom
    exact AlgebraicGeometry.IsNoetherian.mk
  have : IsNoetherian (dP X) := by
    have : IsLocallyNoetherian (dP X) :=
      LocallyOfFiniteType.isLocallyNoetherian (pullback.fst X.hom X.hom ≫ X.hom)
    have : CompactSpace (dP X) :=
      QuasiCompact.compactSpace_of_compactSpace (pullback.fst X.hom X.hom ≫ X.hom)
    exact AlgebraicGeometry.IsNoetherian.mk
  obtain ⟨y, hyz, hy1, hy2⟩ := exists_codim_le_one_not_mem_localSubring (dδ X)
    (fun p => uniqueFactorizationMonoid_stalk_of_smooth (pullback.fst X.hom X.hom ≫ X.hom) p)
    z (ρ r) hr
  by_cases hyU : y ∈ g.domain
  · exact hy2 (dbridge_mem_localSubring hf₀ hV hVe hUne hρ hyU r)
  · have := hdim y hyU
    exact absurd (this.trans hy1) (by norm_num)

end Core

/-- **Weil's extension theorem over an algebraically closed field.** -/
theorem weil_extension_of_isAlgClosed {L : Type u} [Field L] [IsAlgClosed L]
    (X A : Over (Spec (.of L))) [GrpObj A] [IsAbelianVariety L A] [IsSmoothVariety L X.hom]
    [GeometricallyIntegral X.hom]
    (f : X.left.PartialMap A.left) [f.IsOver (Spec (.of L))] :
    ∃ φ : X ⟶ A, f.domain.ι ≫ φ.left = f.hom := by
  have := isSeparated_left (A := A)
  obtain ⟨g, hgo, hgf, hdim, hmax⟩ := exists_maximal (X := X) (A := A) f
  have hdom : g.domain = ⊤ := domain_eq_top g hgo hdim hmax
  have hf₀ : g.hom ≫ A.hom = g.domain.ι ≫ X.hom := Scheme.PartialMap.isOver_iff.mp hgo
  let e : (g.domain : Scheme.{u}) ≅ X.left := X.left.isoOfEq hdom ≪≫ Scheme.topIso X.left
  have he : e.hom = g.domain.ι := by
    simp [e]
  have hι : g.domain.ι ≫ e.inv = 𝟙 _ := by rw [← he]; exact e.hom_inv_id
  refine ⟨Over.homMk (e.inv ≫ g.hom) ?_, ?_⟩
  · rw [Category.assoc, hf₀, ← he]
    simp
  · obtain ⟨W, hW, hWl, hWr, hWe⟩ := hgf
    have hdomW : IsDominant (X.left.homOfLE hWr) := by
      have : IsDominant (X.left.homOfLE hWr ≫ f.domain.ι) := by
        rw [Scheme.homOfLE_ι, isDominant_iff]
        show Dense (Set.range W.ι)
        rw [Scheme.Opens.range_ι]; exact hW
      exact IsDominant.of_comp_of_isOpenImmersion _ f.domain.ι
    simp only [Scheme.PartialMap.restrict_hom] at hWe
    refine ext_of_isDominant_of_isSeparated (terminal.from A.left) (by simp)
      (X.left.homOfLE hWr) ?_
    show X.left.homOfLE hWr ≫ f.domain.ι ≫ e.inv ≫ g.hom = X.left.homOfLE hWr ≫ f.hom
    rw [← hWe, ← Category.assoc (X.left.homOfLE hWr), Scheme.homOfLE_ι, ← Scheme.homOfLE_ι X.left hWl,
      Category.assoc, ← Category.assoc g.domain.ι e.inv g.hom, hι, Category.id_comp]

end KLOS.AV

end
