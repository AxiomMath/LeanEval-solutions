module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.GlueWERel

set_option maxSynthPendingDepth 3

/-!
# Relative Weil extension over `Spec R`: maximal partial map and conclusion
-/

@[expose] public noncomputable section

open CategoryTheory Limits AlgebraicGeometry KLOS.AV

open scoped MonObj

universe u

namespace KLOS.Descent.WE

section Maximal

variable {R : CommRingCat.{u}} {X A : Over (Spec R)} [GrpObj A] [IsProper A.hom]
  [LocallyOfFinitePresentation A.hom]



theorem isSeparated_left : A.left.IsSeparated := by
  have : IsSeparated (A.left ↘ Spec R) := inferInstanceAs (IsSeparated A.hom)
  constructor
  rw [← terminal.comp_from A.hom]
  infer_instance

/-- A partial map equivalent to a partial map over `Spec L` is over `Spec L`. -/
theorem isOver_of_equiv [IsIntegral X.left] {f g : X.left.PartialMap A.left} [f.IsOver (Spec R)]
    (h : g.equiv f) : g.IsOver (Spec R) := by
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
  refine ext_of_isDominant_of_isSeparated (terminal.from (Spec R)) (by simp)
    (X.left.homOfLE hWl) ?_
  simp only [Scheme.PartialMap.restrict_hom] at e
  rw [reassoc_of% e, hf, ← Category.assoc, ← Category.assoc, Scheme.homOfLE_ι, Scheme.homOfLE_ι]

theorem exists_maximal [IsIntegral X.left] [IsNoetherian X.left] (hreg : IsRegular X.left)
    (f : X.left.PartialMap A.left) [f.IsOver (Spec R)] :
    ∃ g : X.left.PartialMap A.left, g.IsOver (Spec R) ∧ g.equiv f ∧
      (∀ x : X.left, x ∉ (g.domain : Set X.left) → 2 ≤ ringKrullDim (X.left.presheaf.stalk x)) ∧
      ∀ (V : X.left.Opens) (h : (V : Scheme.{u}) ⟶ A.left), h ≫ A.hom = V.ι ≫ X.hom →
        X.left.homOfLE (inf_le_left : V ⊓ g.domain ≤ V) ≫ h =
          X.left.homOfLE (inf_le_right : V ⊓ g.domain ≤ g.domain) ≫ g.hom → V ≤ g.domain := by
  have := isSeparated_left (A := A)
  have : IsProper (A.left ↘ Spec R) := inferInstanceAs (IsProper A.hom)
  set r := f.toRationalMap with hr
  set f₁ := r.toPartialMap with hf₁def
  have hf₁ : f₁.toRationalMap = r := Scheme.RationalMap.toRationalMap_toPartialMap r
  have hf₁f : f₁.equiv f := Scheme.PartialMap.toRationalMap_eq_iff.mp hf₁
  have : f₁.IsOver (Spec R) := isOver_of_equiv hf₁f
  obtain ⟨g, hfg, hgb, hres, hdim⟩ :=
    exists_extension_codim_two (S := Spec R) hreg f₁
  have hgf₁ : g.equiv f₁ := ⟨f₁.domain, f₁.dense_domain, hfg, le_rfl, by
    show X.left.homOfLE hfg ≫ g.hom = X.left.homOfLE (le_refl f₁.domain) ≫ f₁.hom
    simpa using hres⟩
  have hgr : g.toRationalMap = r := by
    rw [← hf₁]; exact Scheme.PartialMap.toRationalMap_eq_iff.mpr hgf₁
  have hgover : g.IsOver (Spec R) := Scheme.PartialMap.isOver_iff.mpr (by exact hgb)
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

variable {R : CommRingCat.{u}} {X A : Over (Spec R)} [GrpObj A] [IsProper A.hom]
  [LocallyOfFinitePresentation A.hom] [IsIntegral X.left] [IsNoetherian X.left]
  [IsSeparated X.hom] [IsIntegral (dP X)] [IsNoetherian (dP X)]

instance : IsClosedImmersion (dδ X) := by
  show IsClosedImmersion (pullback.diagonal X.hom)
  infer_instance

/-- The core of Weil's theorem (relative): a maximal partial map whose undefined points have
codimension `≥ 2` is defined everywhere. -/
theorem domain_eq_top
    (hUFD : ∀ p : dP X, UniqueFactorizationMonoid ((dP X).presheaf.stalk p))
    (hsec : ∀ U : X.left.Opens, Dense (U : Set X.left) →
      (∀ x : X.left, x ∉ U → 2 ≤ ringKrullDim (X.left.presheaf.stalk x)) → U ≠ ⊤ →
      ∃ (sz : Spec R ⟶ X.left) (t₀ : Spec R), sz ≫ X.hom = 𝟙 _ ∧ sz t₀ ∉ U ∧
        ∀ W : X.left.Opens, sz t₀ ∈ W →
          ∃ u : Spec R ⟶ X.left, u ≫ X.hom = 𝟙 _ ∧ (∀ t, u t ∈ U) ∧ u t₀ ∈ W)
    (g : X.left.PartialMap A.left) (hgo : g.IsOver (Spec R))
    (hdim : ∀ x : X.left, x ∉ (g.domain : Set X.left) → 2 ≤ ringKrullDim (X.left.presheaf.stalk x))
    (hmax : ∀ (V : X.left.Opens) (h : (V : Scheme.{u}) ⟶ A.left), h ≫ A.hom = V.ι ≫ X.hom →
        X.left.homOfLE (inf_le_left : V ⊓ g.domain ≤ V) ≫ h =
          X.left.homOfLE (inf_le_right : V ⊓ g.domain ≤ g.domain) ≫ g.hom → V ≤ g.domain) :
    g.domain = ⊤ := by
  by_contra hne
  have hf₀ : g.hom ≫ A.hom = g.domain.ι ≫ X.hom := Scheme.PartialMap.isOver_iff.mp hgo
  obtain ⟨sz, t₀, hsz, hzU, hsec'⟩ := hsec g.domain g.dense_domain hdim hne
  have hUne : (g.domain : Set X.left).Nonempty := by
    obtain ⟨x⟩ : Nonempty X.left := inferInstance
    exact (dense_iff_inter_open.mp g.dense_domain) Set.univ isOpen_univ ⟨x, trivial⟩ |>.imp
      fun y hy => hy.2
  have hzt : X.hom (sz t₀) = t₀ := by
    have := congrArg (fun h => h t₀) hsz
    simpa using this
  -- an affine open neighbourhood of the unit section at `t₀`
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, -⟩ := A.left.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ (η[A].left t₀)) isOpen_univ
  have hVe : ∀ y : X.left, y ⤳ sz t₀ → η[A].left (X.hom y) ∈ V := fun y hy => by
    have h1 : η[A].left (X.hom y) ⤳ η[A].left t₀ := by
      rw [← hzt]; exact (hy.map X.hom.continuous).map η[A].left.continuous
    exact h1.mem_open V.2 hxV
  have hξ : genericPoint X.left ∈ g.domain :=
    (genericPoint_spec X.left).mem_open_set_iff g.domain.2 |>.mpr (by simpa using hUne)
  obtain ⟨ρ, hρ⟩ := dexists_genRingMap (f₀ := g.hom) hf₀ hV hξ
    (hVe _ (genericPoint_specializes _))
  have hall : ¬ ∀ r, ρ r ∈ localSubring (dP X) (dδ X (sz t₀)) := by
    intro hall
    obtain ⟨N, hzN, Ψ, hΨ, hag⟩ :=
      dexists_extension_of_mem_localSubring hf₀ hV hUne hρ (dδ X (sz t₀)) hall
    obtain ⟨V', hzV', g', hg'1, hg'2⟩ := dtranslate hf₀ sz hsz t₀ hsec' N hzN Ψ hΨ hag
    exact hzU (hmax V' g' hg'1 hg'2 hzV')
  push Not at hall
  obtain ⟨r, hr⟩ := hall
  obtain ⟨y, hyz, hy1, hy2⟩ := exists_codim_le_one_not_mem_localSubring (dδ X) hUFD
    (sz t₀) (ρ r) hr
  by_cases hyU : y ∈ g.domain
  · exact hy2 (dbridge_mem_localSubring hf₀ hV hUne hρ hyU (hVe y hyz) r)
  · have := hdim y hyU
    exact absurd (this.trans hy1) (by norm_num)

/-- **Weil's extension theorem relative to a base `Spec R`.** -/
theorem weil_rel_closed_aux [IsIntegral X.left] [IsNoetherian X.left] [IsSeparated X.hom]
    [IsIntegral (dP X)] [IsNoetherian (dP X)] (hreg : IsRegular X.left)
    (hUFD : ∀ p : dP X, UniqueFactorizationMonoid ((dP X).presheaf.stalk p))
    (hsec : ∀ U : X.left.Opens, Dense (U : Set X.left) →
      (∀ x : X.left, x ∉ U → 2 ≤ ringKrullDim (X.left.presheaf.stalk x)) → U ≠ ⊤ →
      ∃ (sz : Spec R ⟶ X.left) (t₀ : Spec R), sz ≫ X.hom = 𝟙 _ ∧ sz t₀ ∉ U ∧
        ∀ W : X.left.Opens, sz t₀ ∈ W →
          ∃ u : Spec R ⟶ X.left, u ≫ X.hom = 𝟙 _ ∧ (∀ t, u t ∈ U) ∧ u t₀ ∈ W)
    (f : X.left.PartialMap A.left) [f.IsOver (Spec R)] :
    ∃ φ : X ⟶ A, f.domain.ι ≫ φ.left = f.hom := by
  have := isSeparated_left (A := A)
  obtain ⟨g, hgo, hgf, hdim, hmax⟩ := exists_maximal hreg f
  have hdom : g.domain = ⊤ := domain_eq_top hUFD hsec g hgo hdim hmax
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

end Core

end KLOS.Descent.WE


end
