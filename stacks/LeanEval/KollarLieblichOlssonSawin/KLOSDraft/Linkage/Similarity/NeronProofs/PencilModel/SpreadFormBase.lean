module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.SpreadFormLocal
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.SpreadFormRatio
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.SpreadFormPoint
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.SpreadLine
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.SpreadAuxV

set_option maxSynthPendingDepth 3

/-!
# Points of `Γ` over a base point
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite KLOS.Neron Stacks.SheafOfModules
  Stacks.Divisors Polynomial

open scoped Stacks.ModuleStalk

universe u

namespace KLOS.Lsim

variable {S : Scheme.{u}} {K : Type u} [Field K] {gS : S ⟶ Spec (.of K)}
  {L : S.Modules} [SheafOfModules.IsInvertible S.presheaf S.ringCatSheaf.2 L]
  {s₀ s₁ : Γ(L, ⊤)}

/-- A section vanishes on its own zero scheme. -/
theorem pgs_zeroSchemeι_eq_zero (Y : Scheme.{u}) (M : Y.Modules)
    [SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 M] (σ : Γ(M, ⊤)) :
    pullbackGlobalSections (Stacks.Chow.zeroSchemeOfSection Y M σ).subschemeι M σ = 0 := by
  haveI : SheafOfModules.IsInvertible Y.sheaf.obj Y.ringCatSheaf.property M := ‹_›
  rw [Stacks.Chow.zeroSchemeOfSection_eq_zeroScheme]
  exact (Stacks.Divisors.pullbackSection_eq_zero_iff_factorsThrough_zeroScheme Y M σ _).2
    ⟨𝟙 _, by simp⟩

/-- A point of `Γ` over a base point and over any prescribed point of `𝔸¹_K`. -/
theorem exists_point_of_mem_base_aux (y : Line K) {x : S}
    (h0 : x ∈ zeroSetOf L s₀) (h1 : x ∈ zeroSetOf L s₁) :
    ∃ w : graphZ L s₀ s₁, (graphToLine L s₀ s₁ gS).base w = y ∧
      (graphToS L s₀ s₁).base w = x := by
  classical
  haveI hS : SheafOfModules.IsInvertible S.sheaf.obj S.ringCatSheaf.property L := ‹_›
  -- first zero scheme `Z₀ = Z(s₀)`
  set D₀ := Stacks.Chow.zeroSchemeOfSection S L s₀ with hD₀
  set ι₀ : D₀.subscheme ⟶ S := D₀.subschemeι with hι₀
  have hv₀ : pullbackGlobalSections ι₀ L s₀ = 0 := pgs_zeroSchemeι_eq_zero S L s₀
  let M₁ := (Scheme.Modules.pullback ι₀).obj L
  haveI : SheafOfModules.IsInvertible D₀.subscheme.sheaf.obj D₀.subscheme.ringCatSheaf.property M₁ :=
    Stacks.ChernCap42.isInvertible_sheafObj_modulePullback L ι₀
  haveI : SheafOfModules.IsInvertible D₀.subscheme.presheaf D₀.subscheme.ringCatSheaf.2 M₁ :=
    ‹SheafOfModules.IsInvertible D₀.subscheme.sheaf.obj D₀.subscheme.ringCatSheaf.property M₁›
  set s₁' : Γ(M₁, ⊤) := pullbackGlobalSections ι₀ L s₁ with hs₁'
  set D₁ := Stacks.Chow.zeroSchemeOfSection D₀.subscheme M₁ s₁' with hD₁
  set ι₁ : D₁.subscheme ⟶ D₀.subscheme := D₁.subschemeι with hι₁
  have hv₁ : pullbackGlobalSections ι₁ M₁ s₁' = 0 := pgs_zeroSchemeι_eq_zero _ M₁ s₁'
  -- a point of `Z₁` over `x`
  obtain ⟨w₁, hw₁⟩ : ∃ w₁ : D₁.subscheme, (ι₁ ≫ ι₀).base w₁ = x := by
    have hx0 : x ∈ Set.range ι₀.base := by
      have := h0
      rw [zeroSetOf_eq_supportSet'] at this
      rw [hι₀, Scheme.IdealSheafData.range_subschemeι]
      exact this
    obtain ⟨y₀, hy₀⟩ := hx0
    have hy1 : y₀ ∈ zeroSetOf M₁ s₁' := by
      intro hy
      have := Stacks.NonvanishingPullback.preimage_nonvanishingLocus_pullbackGlobalSections ι₀ L s₁
      have hy' : y₀ ∈ ι₀.base ⁻¹' Stacks.Ample.nonvanishingLocus L s₁ := by
        rw [hs₁'] at hy
        rw [this]; exact hy
      exact h1 (hy₀ ▸ hy')
    rw [zeroSetOf_eq_supportSet'] at hy1
    have : y₀ ∈ Set.range ι₁.base := by
      rw [hι₁, Scheme.IdealSheafData.range_subschemeι]
      exact hy1
    obtain ⟨w₁, hw₁⟩ := this
    exact ⟨w₁, by rw [Scheme.Hom.comp_base, TopCat.comp_app]; simp [hw₁, hy₀]⟩
  set h : D₁.subscheme ⟶ S := ι₁ ≫ ι₀ with hh
  have hvan0 : pullbackGlobalSections h L s₀ = 0 :=
    Stacks.Divisors.pullbackGlobalSections_comp_eq_zero ι₁ ι₀ L s₀ hv₀
  have hvan1 : pullbackGlobalSections h L s₁ = 0 :=
    (Stacks.Divisors.pullbackGlobalSections_comp_eq_zero_iff ι₁ ι₀ L s₁).2 hv₁
  -- the fibre product with the line
  let T := pullback (h ≫ gS) (Line.toSpec K)
  obtain ⟨p, hp1, hp2⟩ : ∃ p : T, (pullback.fst (h ≫ gS) (Line.toSpec K)).base p = w₁ ∧
      (pullback.snd (h ≫ gS) (Line.toSpec K)).base p = y := by
    refine Scheme.Pullback.exists_preimage_pullback w₁ y ?_
    exact Subsingleton.elim _ _
  let z : T ⟶ 𝔸(PUnit.{u+1}; S) := AffineSpace.homOfVector (pullback.fst (h ≫ gS) (Line.toSpec K) ≫ h)
    (fun _ => (pullback.snd (h ≫ gS) (Line.toSpec K)).appTop
      (AffineSpace.coord (Spec (.of K)) PUnit.unit))
  have hz1 : z ≫ lineToBase S = pullback.fst (h ≫ gS) (Line.toSpec K) ≫ h :=
    AffineSpace.homOfVector_over _ _
  have hz2 : z ≫ AffineSpace.map PUnit.{u+1} gS = pullback.snd (h ≫ gS) (Line.toSpec K) := by
    apply AffineSpace.hom_ext
    · rw [Category.assoc, AffineSpace.map_over, ← Category.assoc, hz1, Category.assoc,
        pullback.condition]
    · intro i
      rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, AffineSpace.map_appTop_coord]
      exact AffineSpace.homOfVector_appTop_coord _ _ _
  obtain ⟨g, hg⟩ : ∃ g : T ⟶ graphZ L s₀ s₁, g ≫ graphIotaV L s₀ s₁ = z := by
    rw [exists_factor_graphZ_iff, hz1]
    rw [Stacks.Divisors.pullbackGlobalSections_comp_eq_zero _ h L s₀ hvan0,
      Stacks.Divisors.pullbackGlobalSections_comp_eq_zero _ h L s₁ hvan1, smul_zero, add_zero]
  refine ⟨g.base p, ?_, ?_⟩
  · have : (g ≫ graphToLine L s₀ s₁ gS).base p = y := by
      have e : g ≫ graphToLine L s₀ s₁ gS = z ≫ AffineSpace.map PUnit.{u+1} gS := by
        rw [← hg]; rfl
      rw [e, hz2]; exact hp2
    exact this
  · have : (g ≫ graphToS L s₀ s₁).base p = x := by
      have e : g ≫ graphToS L s₀ s₁ = z ≫ lineToBase S := by
        rw [← hg]; rfl
      rw [e, hz1, Scheme.Hom.comp_base, TopCat.comp_app, hp1]
      exact hw₁
    exact this

/-- **Over a base point the fibre of `Γ` is the whole line**: there is a point of `Γ` over a base
point `x` and over any closed point `(P)` of `𝔸¹_K`.

Math.  Take a field quotient `E` of `κ(x) ⊗_K K[t]/(P)`; `Spec E ⟶ 𝔸¹_S`, `(x, t ↦ \bar t)`, factors
through `Γ` (`exists_factor_graphZ_iff`) because the pull back of `s₀, s₁` to `Spec E` vanish
(`x` is in the zero sets of both). -/
theorem exists_point_of_mem_base (P : K[X]) (hP : Irreducible P) {x : S}
    (h0 : x ∈ zeroSetOf L s₀) (h1 : x ∈ zeroSetOf L s₁) :
    ∃ w : graphZ L s₀ s₁, (graphToLine L s₀ s₁ gS).base w = polyPt P hP ∧
      (graphToS L s₀ s₁).base w = x :=
  exists_point_of_mem_base_aux _ h0 h1

end KLOS.Lsim

end
