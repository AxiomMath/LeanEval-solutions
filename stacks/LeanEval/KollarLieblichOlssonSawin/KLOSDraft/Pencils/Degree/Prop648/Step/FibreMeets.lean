module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.FibresB.PoleOnly
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.FibresB.Local
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.FibresB.Places
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.FibresB.Consts
public import Mathlib
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Reconstruction.ConstantFieldBase
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.LeafProofs.CartierCut
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.Fibres
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Divisors.Dim

set_option maxSynthPendingDepth 3

/-!
# Fibres meet general subvarieties (helper for `fibre_meets`)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS.P648.Step

/-- **A function regular at the valuation rings avoiding the place `V`.**  `R ⊆ K` integrally
closed containing `k`, `F ⊆ K` with a function `h ∈ F` having a pole only at the place `V`.  If `R`
is not "centred at `V`" (`F ∩ R ⊄ V`), then `h ∈ R`. -/
theorem mem_of_pole_only {k K : Type u} [Field k] [Field K] [Algebra k K]
    (F : IntermediateField k K) (R : Subring K) [IsIntegrallyClosedIn R K]
    (hkR : ∀ c : k, algebraMap k K c ∈ R) (V : ValuationSubring F)
    (hcentre : ∃ a : F, (a : K) ∈ R ∧ a ∉ V) (h : F)
    (hV : ∀ W : ValuationSubring F, (∀ c : k, algebraMap k F c ∈ W) → W ≠ V → h ∈ W) :
    (h : K) ∈ R := by
  by_contra hnot
  obtain ⟨𝒱, hR𝒱, hh⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn hnot
  let W : ValuationSubring F := 𝒱.comap (algebraMap F K)
  have hkW : ∀ c : k, algebraMap k F c ∈ W := fun c => hR𝒱 (hkR c)
  by_cases hWV : W = V
  · obtain ⟨a, haR, haV⟩ := hcentre
    apply haV
    rw [← hWV]
    exact hR𝒱 haR
  · exact hh (hV W hkW hWV)

section Geom

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]
  {k : Type u} [Field k] (f : X ⟶ Spec (.of k))

theorem locRing_integrallyClosed' (x : X) :
    IsIntegrallyClosedIn (KLOS.FibresB.locRing x) X.functionField := by
  rw [Subring.isIntegrallyClosedIn_iff]
  intro z hz
  haveI : IsIntegrallyClosed (X.presheaf.stalk x) := IsNormal.stalk_normal x
  have hz' : _root_.IsIntegral (X.presheaf.stalk x) z := by
    let φ := (algebraMap (X.presheaf.stalk x) X.functionField).rangeRestrict
    letI : Algebra (X.presheaf.stalk x) (KLOS.FibresB.locRing x) := φ.toAlgebra
    haveI : IsScalarTower (X.presheaf.stalk x) (KLOS.FibresB.locRing x) X.functionField :=
      IsScalarTower.of_algebraMap_eq fun a => rfl
    haveI : Algebra.IsIntegral (X.presheaf.stalk x) (KLOS.FibresB.locRing x) :=
      ⟨fun r => by
        obtain ⟨a, rfl⟩ := (RingHom.rangeRestrict_surjective _) r
        exact (isIntegral_algebraMap : _root_.IsIntegral (X.presheaf.stalk x) (algebraMap (X.presheaf.stalk x) (KLOS.FibresB.locRing x) a))⟩
    exact isIntegral_trans (R := X.presheaf.stalk x) (A := KLOS.FibresB.locRing x) z hz
  obtain ⟨a, ha⟩ := IsIntegrallyClosed.isIntegral_iff.1 hz'
  exact ⟨a, ha⟩

/-- `F ∩ 𝒪_{X,y}` as a valuation subring of the pencil field `F`. -/
abbrev pV (F : PencilField f) {y : X} (hy : coheight y = 1) : ValuationSubring F :=
  @KLOS.FibresB.pVal X _ _ _ k _ (functionFieldAlgebra f) F y hy

/-- A function `h ∈ F` with a pole only at the place of the vertical divisor `y` is regular at
every point `x` outside the closed fibre of `y`. -/
theorem exists_pole_only_regular (F : PencilField f) (hF : F.IsPencil f)
    [hess : @Algebra.EssFiniteType k F _ _ (by letI := functionFieldAlgebra f; exact inferInstance)]
    {y : X} (hy : coheight y = 1) (hV : pV f F hy ≠ ⊤) :
    ∃ h : F, h ∉ pV f F hy ∧ ∀ x : X, ¬ (pRing f F x ≤ pRing f F y) →
      (h : X.functionField) ∈ KLOS.FibresB.locRing x := by
  letI := functionFieldAlgebra f
  obtain ⟨h, hh, hW⟩ := KLOS.FibresB.exists_pole_only_at F hF (pV f F hy) hV
    (fun c => KLOS.FibresB.algebraMap_mem_locRing f c y)
  refine ⟨h, hh, fun x hx => ?_⟩
  haveI := locRing_integrallyClosed' x
  refine mem_of_pole_only F (KLOS.FibresB.locRing x) (fun c => KLOS.FibresB.algebraMap_mem_locRing f c x)
    (pV f F hy) ?_ h hW
  obtain ⟨a, ha, haV⟩ := Set.not_subset.1 hx
  obtain ⟨b, hb, hbx⟩ := (KLOS.FibresB.mem_pencilRing_iff F x a).1 ha
  refine ⟨b, hbx, fun hbV => haV ?_⟩
  rw [← hb]
  exact (KLOS.FibresB.mem_pencilRing_iff F y _).2 ⟨b, rfl, hbV⟩

end Geom

section Gen

variable {X : Scheme.{u}} [IsIntegral X] {k : Type u} [Field k] (f : X ⟶ Spec (.of k))

theorem exists_poly_nonunit_gen {Z : Scheme.{u}} [IsIntegral Z] (ι : Z ⟶ X) [IsClosedImmersion ι]
    (hg : IsProper (ι ≫ f)) (h : X.functionField)
    (hreg : ∀ x : Z, ∃ a : X.presheaf.stalk (ι x),
      algebraMap (X.presheaf.stalk (ι x)) X.functionField a = h) :
    letI := functionFieldAlgebra f
    ∃ p : Polynomial k, p.Monic ∧ ∃ q : X.presheaf.stalk (ι (genericPoint Z)), ¬ IsUnit q ∧
      algebraMap (X.presheaf.stalk (ι (genericPoint Z))) X.functionField q =
        Polynomial.aeval h p := by
  letI := functionFieldAlgebra f
  set η := genericPoint Z with hη
  let θ := ι.stalkMap η
  obtain ⟨aw, haw⟩ := hreg η
  let H : Z.functionField := θ.hom aw
  -- `H` is regular at every point of `Z`
  have hH : ∀ x : Z, H ∈ (algebraMap (Z.presheaf.stalk x) Z.functionField).range := by
    intro x
    obtain ⟨ax, hax⟩ := hreg x
    refine ⟨(ι.stalkMap x).hom ax, ?_⟩
    have hspec : η ⤳ x := genericPoint_specializes x
    have nat' : θ.hom ((X.presheaf.stalkSpecializes (hspec.map ι.continuous)).hom ax) =
        (Z.presheaf.stalkSpecializes hspec).hom ((ι.stalkMap x).hom ax) := by
      have := congrArg (fun φ => φ.hom ax) (Scheme.Hom.stalkSpecializes_stalkMap ι η x hspec)
      simpa using this
    have hax' : (X.presheaf.stalkSpecializes (hspec.map ι.continuous)).hom ax = aw := by
      apply IsFractionRing.injective (X.presheaf.stalk (ι η)) X.functionField
      exact (Scheme.algebraMap_stalkSpecializes (hspec.map ι.continuous) ax).trans (hax.trans haw.symm)
    rw [hax'] at nat'
    exact nat'.symm
  obtain ⟨s, hs⟩ := Scheme.exists_globalSection_of_forall_mem_range_stalk hH
  haveI := hg
  letI : Algebra k Γ(Z, ⊤) := ((Scheme.ΓSpecIso (.of k)).inv ≫ (ι ≫ f).appTop).hom.toAlgebra
  haveI : Module.Finite k Γ(Z, ⊤) :=
    Stacks.AlgebraicGeometry.ProperSectionsGeom.moduleFinite_globalSections_of_isProper k (ι ≫ f)
  haveI : Algebra.IsIntegral k Γ(Z, ⊤) := Algebra.IsIntegral.of_finite k _
  obtain ⟨p, hpm, hps⟩ := Algebra.IsIntegral.isIntegral (R := k) s
  let ψ : Γ(Z, ⊤) →+* Z.functionField := (Z.presheaf.germ ⊤ η trivial).hom
  let E : k →+* X.presheaf.stalk (ι η) :=
    (X.presheaf.germ ⊤ (ι η) trivial).hom.comp (f.appTop.hom.comp (Scheme.ΓSpecIso (.of k)).inv.hom)
  -- compatibility of the structure maps
  have hcomp : θ.hom.comp E = ψ.comp (algebraMap k Γ(Z, ⊤)) := by
    ext c
    have := congrArg (fun φ => φ.hom (f.appTop.hom ((Scheme.ΓSpecIso (.of k)).inv.hom c)))
      (Scheme.Hom.germ_stalkMap ι ⊤ η trivial)
    exact this
  have hEK : (algebraMap (X.presheaf.stalk (ι η)) X.functionField).comp E = algebraMap k X.functionField := by
    ext c
    haveI : Nonempty (⊤ : X.Opens) := ⟨⟨ι η, trivial⟩⟩
    exact Scheme.algebraMap_germ_eq_germToFunctionField X (U := ⊤) (x := ι η) trivial _
  refine ⟨p, hpm, Polynomial.eval₂ E aw p, ?_, ?_⟩
  · intro hu
    have h1 : IsUnit (θ.hom (Polynomial.eval₂ E aw p)) := hu.map _
    rw [Polynomial.hom_eval₂, hcomp] at h1
    have h2 : Polynomial.eval₂ (ψ.comp (algebraMap k Γ(Z, ⊤))) H p = 0 := by
      have := congrArg ψ hps
      rw [Polynomial.hom_eval₂, map_zero] at this
      have hsψ : ψ s = H := hs
      rw [hsψ] at this
      exact this
    rw [h2] at h1
    exact not_isUnit_zero h1
  · rw [Polynomial.hom_eval₂, hEK, haw, Polynomial.aeval_def]
end Gen

section Final

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] {k : Type u} [Field k]
  (f : X ⟶ Spec (.of k)) [IsProper f]

/-- **Fibres meet subvarieties in general position** (valuation-theoretic proof): if `closure {z}`
misses the closed fibre of the vertical divisor `y`, then a function with a pole only at the place
of `y` is regular on `closure {z}`, hence algebraic over `k`, hence `z` lies on a vertical divisor. -/
theorem exists_mem_closure_pFibre (F : PencilField f) (hF : F.IsPencil f)
    [hess : @Algebra.EssFiniteType k F _ _ (by letI := functionFieldAlgebra f; exact inferInstance)]
    {y : CodimOne X} (hy : pVertical f F y) (z : X)
    (hz : ∀ D ∈ pTPencil f F, z ∉ tSupp D) :
    ∃ x ∈ closure ({z} : Set X), pRing f F x ≤ pRing f F y := by
  by_contra hne
  push Not at hne
  letI := functionFieldAlgebra f
  have hy1 : coheight y.1 = 1 := y.2
  have hV : pV f F hy1 ≠ ⊤ := (KLOS.FibresB.isVertical_iff F hy1).1 hy
  obtain ⟨h, hh, hreg⟩ := exists_pole_only_regular f F hF hy1 hV
  set W := Stacks.Chow.integralComponentAt z with hWdef
  haveI hWi : IsIntegral W.subscheme := Stacks.Chow.isIntegral_integralComponentAt z
  have hηz : W.subschemeι (genericPoint W.subscheme) = z :=
    Stacks.Chow.genericPointOf_integralComponentAt z
  have hrange : Set.range W.subschemeι = closure ({z} : Set X) := by
    rw [Scheme.IdealSheafData.range_subschemeι, Stacks.Chow.coe_support_integralComponentAt]
  have hreg' : ∀ x : W.subscheme, ∃ a : X.presheaf.stalk (W.subschemeι x),
      algebraMap (X.presheaf.stalk (W.subschemeι x)) X.functionField a = (h : X.functionField) := by
    intro x
    exact hreg _ (hne _ (hrange ▸ ⟨x, rfl⟩))
  obtain ⟨p, hpm, q, hq, hqp⟩ :=
    exists_poly_nonunit_gen f W.subschemeι (inferInstance) (h : X.functionField) hreg'
  generalize hwdef : W.subschemeι (genericPoint W.subscheme) = w at q hq hqp
  have hwz : w = z := hwdef ▸ hηz
  subst hwz
  -- `g = p(h)` is a nonzero element of `F`
  have hgF : (algebraMap F X.functionField (Polynomial.aeval h p)) =
      Polynomial.aeval (h : X.functionField) p := by
    exact (Polynomial.aeval_algebraMap_apply (A := F) X.functionField h p).symm
  have hg0 : Polynomial.aeval (h : X.functionField) p ≠ 0 := by
    intro H0
    rw [← hgF] at H0
    have H1 : Polynomial.aeval h p = 0 := (algebraMap F X.functionField).injective
      (by rw [H0, map_zero])
    have hint : IsIntegral k h := ⟨p, hpm, by rw [← Polynomial.aeval_def]; exact H1⟩
    exact hh (KLOS.FibresB.Places.mem_of_isIntegral (pV f F hy1)
      (fun c => KLOS.FibresB.algebraMap_mem_locRing f c y.1) hint)
  have hq0' : algebraMap (X.presheaf.stalk w) X.functionField q ≠ 0 := by rw [hqp]; exact hg0
  have hq0 : q ≠ 0 := fun h0 => hq0' (by rw [h0, map_zero])
  have hqm : q ∈ (IsLocalRing.closedPoint (X.presheaf.stalk w)).asIdeal := by
    show q ∈ IsLocalRing.maximalIdeal _
    exact hq
  obtain ⟨y', hy'c, hy'Q, hord⟩ := KLOS.Pdeg.exists_codimOne_ord_ne_zero w hq0
    (IsLocalRing.closedPoint (X.presheaf.stalk w)) hqm
  rw [Scheme.fromSpecStalk_closedPoint] at hy'Q
  -- `y'` is vertical
  have hvert : pVertical f F ⟨y', hy'c⟩ := by
    refine (KLOS.FibresB.isVertical_iff F hy'c).2 fun htop => hord ?_
    set g : F := Polynomial.aeval h p with hgdef
    have hgK : (g : X.functionField) = algebraMap (X.presheaf.stalk w) X.functionField q := by
      rw [hqp]; exact hgF
    have hg0' : (g : X.functionField) ≠ 0 := by rw [hgK]; exact hq0'
    have etop : pV f F hy'c = ⊤ := htop
    have h1 : g ∈ pV f F hy'c := by rw [etop]; trivial
    have h2 : g⁻¹ ∈ pV f F hy'c := by rw [etop]; trivial
    have h1' := (KLOS.FibresB.mem_locRing_iff_zero_le_ord hy'c hg0').1 h1
    have h2' := (KLOS.FibresB.mem_locRing_iff_zero_le_ord hy'c (by simpa using hg0')).1 h2
    have h2'' : 0 ≤ X.ord ((g : X.functionField)⁻¹) y' := h2'
    rw [KLOS.ord_inv hg0'] at h2''
    rw [← hgK]
    omega
  -- `z` lies in the member through `y'`
  refine hz _ ⟨⟨y', hy'c⟩, hvert, rfl⟩ ?_
  refine Set.mem_iUnion₂.2 ⟨⟨y', hy'c⟩, ⟨hvert, rfl, rfl⟩, ?_⟩
  exact specializes_iff_mem_closure.1 hy'Q

end Final

end KLOS.P648.Step

end
