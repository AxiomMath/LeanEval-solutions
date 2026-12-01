module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Prop648.TDeg.Leaves
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Prop648.TDeg.CurveLemmas
public import StacksFrontier.AlgebraicGeometry.Properties.DimensionFunctionClosure
public import StacksFrontier.AlgebraicGeometry.SchemeTheoreticImage.ImmersionClosure
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Divisors.Dim
public import StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersections.ClosedImmersionTransport
public import StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersections.FiniteDominant
public import StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersections.IsomorphismInvariance
public import StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersections.PicardForm

set_option maxSynthPendingDepth 3

/-!
# Degree of `𝒪(mΔ)` on a curve missing the base locus (book 6.2.6)

From a `PencilCurve` (parameter curve `Γ` and `g_c : C → Γ`): `deg_{𝒪(mΔ_y)}(C) = deg(g_c) · m ·
[κ(pl y) : k]` (and `0` when `C` is contracted to a point).  This is Stacks 0BET
(`intersectionNumber_pullback_eq_degreeOver_mul`) applied to `g_c`, together with
`Δ_y|_C = g_c^*[pl y]`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS.P648.TDeg

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] {k : Type u} [Field k]
  {f : X ⟶ Spec (.of k)} [IsProper f] {F : PencilField f}

/-! Two small lemmas copied (with minor changes) from `KLOSDraft/Picard/HodgeBasics/Curves.lean`
(avoiding its heavy import closure, which slows instance search elsewhere). -/

theorem topologicalKrullDim_integralComponentAt' {A : Scheme.{u}} (x : A) :
    topologicalKrullDim (Stacks.Chow.integralComponentAt x).subscheme =
      (Order.height x : WithBot ℕ∞) := by
  have hrange : Set.range (Stacks.Chow.integralComponentAt x).subschemeι.base =
      closure ({x} : Set A) := by
    rw [Scheme.IdealSheafData.range_subschemeι, Stacks.Chow.coe_support_integralComponentAt]
  rw [← topologicalKrullDim_closure_singleton_eq_height]
  calc topologicalKrullDim (Stacks.Chow.integralComponentAt x).subscheme
      = topologicalKrullDim (Set.univ : Set (Stacks.Chow.integralComponentAt x).subscheme) :=
        (IsHomeomorph.topologicalKrullDim_eq _ (Homeomorph.Set.univ _).isHomeomorph).symm
    _ = topologicalKrullDim (Set.range (Stacks.Chow.integralComponentAt x).subschemeι.base) := by
        rw [← Set.image_univ]
        exact ((Stacks.Chow.integralComponentAt x).subschemeι.isClosedEmbedding.homeomorphImage
          Set.univ).isHomeomorph.topologicalKrullDim_eq
    _ = topologicalKrullDim (closure ({x} : Set A)) := by rw [hrange]

theorem cycleDegree_eq_intersectionNumber' {X : Scheme.{u}} {f : X ⟶ Spec (.of k)} [IsProper f]
    (L : X.Modules) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L]
    (x : X) (d : ℕ) (hd : (height x).toNat = d)
    (hdim : topologicalKrullDim (Stacks.Chow.integralComponentAt x).subscheme ≤ d) :
    cycleDegree k f L x =
      intersectionNumber k f (Stacks.Chow.integralComponentAt x).subschemeι d hdim (fun _ => L) := by
  subst hd
  simp [cycleDegree, hdim]

section Setup

variable (P : PencilCurve f F) (c : X) (hc : IsCurvePt c)
  (hcB : Disjoint (closure {c}) (pBase f F))

attribute [local instance] curveSch_isIntegral

attribute [local instance] PencilCurve.isIntegral PencilCurve.isLocallyNoetherian
  PencilCurve.isNormal PencilCurve.isProper

theorem PencilCurve.isProper_curve : IsProper (curveι c ≫ f) := inferInstance

theorem PencilCurve.isProper_curveMap : IsProper (P.curveMap c hc hcB) := by
  haveI := P.isProper
  haveI : IsProper (curveι c ≫ f) := inferInstance
  have h := P.curveMap_comp c hc hcB
  haveI : IsProper (P.curveMap c hc hcB ≫ P.gΓ) := by rw [h]; infer_instance
  exact IsProper.of_comp (P.curveMap c hc hcB) P.gΓ

theorem PencilCurve.lft_curveMap : LocallyOfFiniteType (P.curveMap c hc hcB) := by
  have h : LocallyOfFiniteType (P.curveMap c hc hcB ≫ P.gΓ) := by
    rw [P.curveMap_comp c hc hcB]; infer_instance
  exact LocallyOfFiniteType.of_comp (f := P.curveMap c hc hcB) (g := P.gΓ) h

/-- The degree of `C → Γ` (`0` if `C` is contracted to a point). -/
def PencilCurve.degC : ℕ :=
  if h : IsDominant (P.curveMap c hc hcB) then
    haveI := P.lft_curveMap c hc hcB
    haveI := h
    degreeOver (P.curveMap c hc hcB)
  else 0

theorem PencilCurve.degC_of_dominant (h : IsDominant (P.curveMap c hc hcB)) :
    haveI := P.lft_curveMap c hc hcB
    P.degC c hc hcB = degreeOver (P.curveMap c hc hcB) := by
  unfold PencilCurve.degC; exact dif_pos h

theorem PencilCurve.degC_of_not_dominant (h : ¬ IsDominant (P.curveMap c hc hcB)) :
    P.degC c hc hcB = 0 := by
  unfold PencilCurve.degC; exact dif_neg h

theorem topologicalKrullDim_curveSch' (hc : IsCurvePt c) : topologicalKrullDim (curveSch c) = 1 := by
  have := topologicalKrullDim_integralComponentAt' c
  rw [hc] at this
  simpa using this

/-- Restriction to the curve `C`: `deg_L(C) = (ι^*L · C)_C`. -/
theorem cycleDegree_eq_restrict (L : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L] :
    cycleDegree k f L c =
      intersectionNumber k (curveι c ≫ f) (𝟙 (curveSch c)) 1
        (topologicalKrullDim_curveSch' c hc).le (fun _ => (Scheme.Modules.pullback (curveι c)).obj L) := by
  have hdim := topologicalKrullDim_curveSch' c hc
  have h1 : (height c).toNat = 1 := by rw [hc]; rfl
  rw [cycleDegree_eq_intersectionNumber' L c 1 h1 hdim.le]
  have hker_eq : (curveι c).ker = Stacks.Chow.integralComponentAt c :=
    Scheme.IdealSheafData.ker_subschemeι _
  have hker : topologicalKrullDim (curveι c).ker.subscheme ≤ ((1 : ℕ) : WithBot ℕ∞) := by
    rw [hker_eq]; exact hdim.le
  have := intersectionNumber_subschemeι_ker_eq (k := k) f (curveι c) 1 hdim hker (fun _ => L)
  rw [this]
  exact (intersectionNumber_congr_ideal k f hker_eq 1 hker hdim.le _).symm

/-- Degree of `𝒪(mΔ_y)` on the curve `C` (book 6.2.6). -/
theorem PencilCurve.cycleDegree_eq (y : CodimOne X) (hy : pVertical f F y) (m : ℕ)
    (hloc : Div.IsLocPrincipal (m • fDiv f F y)) :
    haveI := OD_isInvertibleModule hloc
    cycleDegree k f (OD (m • fDiv f F y)) c =
      P.degC c hc hcB * (m * Stacks.EtaleCohomology.residueDegree P.gΓ (P.pl y).1) := by
  haveI := OD_isInvertibleModule hloc
  obtain ⟨hΓ, ⟨e⟩⟩ := P.curveMap_pullback c hc hcB y hy m hloc
  haveI := OD_isInvertibleModule hΓ
  haveI := P.isProper_curveMap c hc hcB
  haveI := P.lft_curveMap c hc hcB
  set g := P.curveMap c hc hcB with hg
  have hdim := topologicalKrullDim_curveSch' c hc
  have hdim' : topologicalKrullDim (curveSch c) = ((1 : ℕ) : WithBot ℕ∞) := by simpa using hdim
  rw [cycleDegree_eq_restrict c hc]
  have step2 : intersectionNumber k (curveι c ≫ f) (𝟙 (curveSch c)) 1 hdim.le
      (fun _ => (Scheme.Modules.pullback (curveι c)).obj (OD (m • fDiv f F y))) =
      intersectionNumber k (g ≫ P.gΓ) (𝟙 (curveSch c)) 1 hdim.le
      (fun _ => (Scheme.Modules.pullback g).obj
        (OD (Pi.single (P.pl y) (m : ℤ) : Div P.Γ))) := by
    haveI : IsProper (g ≫ P.gΓ) := by rw [hg, P.curveMap_comp c hc hcB]; infer_instance
    refine (intersectionNumber_congr_structure (k := k) (f := curveι c ≫ f) (f' := g ≫ P.gΓ)
      (P.curveMap_comp c hc hcB).symm _ 1 _ _).trans ?_
    exact intersectionNumber_eq_of_forall_iso k _ _ 1 hdim.le _ _ (fun q => ⟨e⟩)
  rw [step2]
  haveI : IsProper (g ≫ P.gΓ) := by rw [hg, P.curveMap_comp c hc hcB]; infer_instance
  by_cases hdom : IsDominant g
  · -- the dominant case
    haveI := hdom
    have hsurj : Surjective g := by
      refine ⟨fun x => ?_⟩
      have hx := (isDominant_iff g).mp hdom x
      rwa [g.isClosedMap.isClosed_range.closure_eq] at hx
    have : Surjective (𝟙 (curveSch c) ≫ g) := by rw [Category.id_comp]; exact hsurj
    have : Surjective (𝟙 (curveSch c) ≫ g).imageι := surjective_imageι (𝟙 (curveSch c) ≫ g)
    have : IsIso (𝟙 (curveSch c) ≫ g).imageι :=
      isIso_of_isClosedImmersion_of_surjective (𝟙 (curveSch c) ≫ g).imageι
    have : IsIntegral (𝟙 (curveSch c) ≫ g).image := Stacks.Chow.isIntegral_image _
    have : IsProper (𝟙 (curveSch c) ≫ g).toImage := Stacks.Chow.isProper_toImage _
    have hIm : topologicalKrullDim (𝟙 (curveSch c) ≫ g).image = ((1 : ℕ) : WithBot ℕ∞) :=
      (IsHomeomorph.topologicalKrullDim_eq (𝟙 (curveSch c) ≫ g).imageι
        (isHomeomorph_iff_isEmbedding_surjective.mpr
          ⟨(𝟙 (curveSch c) ≫ g).imageι.isEmbedding, (𝟙 (curveSch c) ≫ g).imageι.surjective⟩)).trans
        (by simpa using P.dim_eq)
    have hpull := intersectionNumber_pullback_eq_degreeOver_mul k (g ≫ P.gΓ) P.gΓ g rfl
      (𝟙 (curveSch c)) 1 hdim' (fun _ : Fin 1 => OD (Pi.single (P.pl y) (m : ℤ) : Div P.Γ)) hIm
    have hdeg : degreeOver g = degreeOver (𝟙 (curveSch c) ≫ g).toImage :=
      degreeOver_eq_degreeOver_of_isIso g (𝟙 (curveSch c) ≫ g).toImage (𝟙 (curveSch c) ≫ g).imageι
        ((𝟙 (curveSch c) ≫ g).toImage_imageι.trans (Category.id_comp g))
    have hint : intersectionNumber k P.gΓ (𝟙 (curveSch c) ≫ g).imageι 1 hIm.le
        (fun _ : Fin 1 => OD (Pi.single (P.pl y) (m : ℤ) : Div P.Γ)) =
        intersectionNumber k P.gΓ (𝟙 P.Γ) 1 P.dim_eq.le
        (fun _ : Fin 1 => OD (Pi.single (P.pl y) (m : ℤ) : Div P.Γ)) :=
      intersectionNumber_eq_intersectionNumber_id k P.gΓ (𝟙 (curveSch c) ≫ g).imageι 1 hIm.le
        P.dim_eq.le _
    rw [hpull, ← hdeg, hint, intersectionNumber_OD_point P.gΓ P.dim_eq (P.pl y) m hΓ]
    have hdegC : P.degC c hc hcB = degreeOver g := by
      unfold PencilCurve.degC; exact dif_pos hdom
    rw [hdegC]
  · -- the contracted case
    have hdegC0 : P.degC c hc hcB = 0 := by
      unfold PencilCurve.degC; exact dif_neg hdom
    rw [hdegC0, Nat.cast_zero, zero_mul]
    refine intersectionNumber_pullback_eq_zero k (g ≫ P.gΓ) P.gΓ g rfl (𝟙 (curveSch c)) 1 hdim'.le
      (fun _ : Fin 1 => OD (Pi.single (P.pl y) (m : ℤ) : Div P.Γ)) ?_
    -- the image of `C` is the closed point `g(η)`
    have htne : g.base (genericPoint (curveSch c)) ≠ genericPoint P.Γ := by
      intro h
      apply hdom
      rw [isDominant_iff, denseRange_iff_closure_range]
      refine Set.eq_univ_of_univ_subset ?_
      rw [← (genericPoint_spec P.Γ).def, ← h]
      exact closure_mono (by simp)
    have hht := height_eq_zero_of_ne_generic P.gΓ P.dim_eq _ htne
    have hrange : Set.range (𝟙 (curveSch c) ≫ g).imageι =
        closure {g.base (genericPoint (curveSch c))} := by
      rw [Scheme.Hom.range_imageι]
      apply Set.Subset.antisymm
      · refine closure_minimal ?_ isClosed_closure
        rintro _ ⟨z, rfl⟩
        have hz : z ∈ closure {genericPoint (curveSch c)} := by
          rw [(genericPoint_spec (curveSch c)).def]; trivial
        exact map_mem_closure g.continuous hz (by simp)
      · exact closure_mono (by simp)
    have hdimIm : topologicalKrullDim (𝟙 (curveSch c) ≫ g).image = 0 := by
      have e1 : topologicalKrullDim (𝟙 (curveSch c) ≫ g).image =
          topologicalKrullDim (Set.range (𝟙 (curveSch c) ≫ g).imageι) := by
        calc topologicalKrullDim (𝟙 (curveSch c) ≫ g).image
            = topologicalKrullDim (Set.univ : Set (𝟙 (curveSch c) ≫ g).image) :=
              (IsHomeomorph.topologicalKrullDim_eq _ (Homeomorph.Set.univ _).isHomeomorph).symm
          _ = _ := by
              rw [← Set.image_univ]
              exact ((𝟙 (curveSch c) ≫ g).imageι.isClosedEmbedding.homeomorphImage
                Set.univ).isHomeomorph.topologicalKrullDim_eq
      rw [e1, hrange, topologicalKrullDim_closure_singleton_eq_height, hht]
      rfl
    rw [hdimIm]
    exact_mod_cast Nat.one_pos

end Setup

end KLOS.P648.TDeg

end
