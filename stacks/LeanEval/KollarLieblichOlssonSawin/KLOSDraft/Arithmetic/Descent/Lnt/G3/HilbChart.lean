module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.Lnt.G3.HilbertDivisor
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.Lnt.G3.CartierLocus
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.Lnt.G3.CartierKPoint
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.Lnt.G3.Connect
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.Lnt.G3.NoetherianOpens
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.Lnt.G3.FibreChi
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.Lnt.G3.HilbBridge
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.Lnt.G3.CartierBridge
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.Lnt.G3.HilbKPoints
public import StacksFrontier.AlgebraicGeometry.Spaces.ChowLemma.Basic

set_option maxSynthPendingDepth 3

/-!
# Hilbert-scheme charts and `k`-points of the Hilbert functor

Auxiliary results for the Hilbert-scheme step (G3) of the Lang–Néron argument. We compare closed
subschemes through their ideal sheaves, describe membership of base-changed Hilbert families,
produce affine étale charts of algebraic spaces over the big fppf site, lift `k`-points through an
étale surjective chart over an algebraically closed field, and conclude the existence of a chart of
the Hilbert functor for closed subschemes of a surface with a given Hilbert polynomial.

## Main results
* `KLOS.Descent.Lnt.G3.exists_affine_chart` : an algebraic space quasi-compact over an object with
  affine structure map admits an affine étale surjective chart.
* `KLOS.Descent.Lnt.G3.exists_section_of_etale_surjective` : an étale surjective scheme over an
  algebraically closed field has a rational point.
* `KLOS.Descent.Lnt.G3.exists_hilbChart_of_isAmple` : `exists_hilbChart` under an ampleness
  hypothesis.

## References
* [Kollár–Lieblich–Olsson–Sawin, *Topological reconstruction theorems for varieties*], Lang–Néron descent (see `BLUEPRINT-LangNeron.md`).
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.Divisors Opposite

universe u

namespace KLOS.Descent.Lnt.G3

open AlgebraicGeometry.Space

section Schemes

/-- Two ideal sheaves with the same factorisations of their closed subschemes coincide. -/
theorem idealSheaf_eq_of_factors {Y : Scheme.{u}} (I J : Y.IdealSheafData)
    (h₁ : ∃ g : J.subscheme ⟶ I.subscheme, g ≫ I.subschemeι = J.subschemeι)
    (h₂ : ∃ g : I.subscheme ⟶ J.subscheme, g ≫ J.subschemeι = I.subschemeι) : I = J := by
  apply le_antisymm
  · have := (factorsThrough_ideal_iff_ideal_le_ker _ _).1 h₁
    rwa [Scheme.IdealSheafData.ker_subschemeι] at this
  · have := (factorsThrough_ideal_iff_ideal_le_ker _ _).1 h₂
    rwa [Scheme.IdealSheafData.ker_subschemeι] at this

/-- A map `c : T ⟶ Y` factors through `(Z.comap m).subscheme` iff `c ≫ m` factors through
`Z.subscheme`. -/
theorem factors_comap_iff {Y Y' T : Scheme.{u}} (Z : Y'.IdealSheafData) (m : Y ⟶ Y')
    (c : T ⟶ Y) :
    (∃ l : T ⟶ (Z.comap m).subscheme, l ≫ (Z.comap m).subschemeι = c) ↔
      ∃ l : T ⟶ Z.subscheme, l ≫ Z.subschemeι = c ≫ m := by
  rw [factorsThrough_ideal_iff_ideal_le_ker, factorsThrough_ideal_iff_ideal_le_ker,
    Scheme.Hom.ker_comp, Scheme.IdealSheafData.le_map_iff_comap_le]

end Schemes

section Site

variable {X : Scheme.{u}} {k : Type u} [Field k] (f : X ⟶ Spec (.of k)) [IsProper f]
  [IsIntegral X] [IsNoetherian X] (H : X.Modules)
  [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 H]

section Chart

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

local notation "𝒯" => BigFppfOver.toScheme B S hS

theorem flat_to_field {Y : Scheme.{u}} {k : Type u} [Field k] (g : Y ⟶ Spec (.of k)) :
    Flat g := inferInstance

section Pts

theorem chartOf_id_eq_idTest {UK : BigFppfOver B S hS} :
    (chartOf (𝟙 UK) : SchemesOverPresheaf B S hS (schemeSpace UK)) = idTest (UK := UK) := rfl

open AlgebraicGeometry.Space in
/-- Membership of the base-change point in a base-changed family. -/
theorem mem_baseChange_iff {UK Ut Uw Uw' : BigFppfOver B S hS} (g : Ut ⟶ UK) (h : Uw ⟶ UK)
    (u : Uw' ⟶ Uw) (z : HilbertFamily (schemeSpaceMap g) (chartOf h))
    (U' : BigFppfOver B S hS) (c : U' ⟶ Ut) (a : U' ⟶ Uw') (hca : c ≫ g = a ≫ (u ≫ h)) :
    (basePoint g (u ≫ h) c a hca).app (Opposite.op U') (𝟙 U') ∈
        (z.baseChange (HilbertFamilyOver.restrict (Y := schemeSpace UK) u (yoneda.map h))).Z.obj (Opposite.op U') ↔
      (basePoint g h c (a ≫ u) (by rw [hca, Category.assoc])).app (Opposite.op U') (𝟙 U') ∈
        z.Z.obj (Opposite.op U') := by
  have key : (schemeBaseChangeMap (schemeSpaceMap g)
        (HilbertFamilyOver.restrict (Y := schemeSpace UK) u (yoneda.map h))).app (Opposite.op U')
      ((basePoint g (u ≫ h) c a hca).app (Opposite.op U') (𝟙 U')) =
      (basePoint g h c (a ≫ u) (by rw [hca, Category.assoc])).app (Opposite.op U') (𝟙 U') := by
    have eq : basePoint g (u ≫ h) c a hca ≫ schemeBaseChangeMap (schemeSpaceMap g)
        (HilbertFamilyOver.restrict (Y := schemeSpace UK) u (yoneda.map h)) =
        basePoint g h c (a ≫ u) (by rw [hca, Category.assoc]) := by
      apply pullback.hom_ext
      · simp only [basePoint, schemeBaseChangeMap, Category.assoc, pullback.lift_fst,
          pullback.lift_snd]
        exact (pullback.lift_fst _ _ _).trans (pullback.lift_fst _ _ _).symm
      · simp only [basePoint, schemeBaseChangeMap, HilbertFamilyOver.restrict, Category.assoc,
          pullback.lift_fst, pullback.lift_snd]
        refine (Category.assoc _ _ _).symm.trans ?_
        refine (congrArg (· ≫ yoneda.map u) (pullback.lift_snd _ _ _)).trans ?_
        refine (Functor.map_comp yoneda a u).symm.trans ?_
        exact (pullback.lift_snd _ _ _).symm
    have := yonedaEquiv_comp (basePoint g (u ≫ h) c a hca) (schemeBaseChangeMap (schemeSpaceMap g)
        (HilbertFamilyOver.restrict (Y := schemeSpace UK) u (yoneda.map h)))
    rw [eq] at this
    exact this.symm
  show (schemeBaseChangeMap (schemeSpaceMap g)
        (HilbertFamilyOver.restrict (Y := schemeSpace UK) u (yoneda.map h))).app (Opposite.op U')
      ((basePoint g (u ≫ h) c a hca).app (Opposite.op U') (𝟙 U')) ∈ z.Z.obj (Opposite.op U') ↔ _
  rw [key]

theorem mem_congr {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y)
    {T1 T2 : SchemesOverPresheaf B S hS Y} (hT : T1 = T2)
    {Z1 : Subfunctor (schemeBaseChange f T1)} {Z2 : Subfunctor (schemeBaseChange f T2)}
    (hZ : Z1 ≍ Z2) {U : (BigFppfOver B S hS)ᵒᵖ} {p1 : (schemeBaseChange f T1).obj U}
    {p2 : (schemeBaseChange f T2).obj U} (hp : p1 ≍ p2) : p1 ∈ Z1.obj U ↔ p2 ∈ Z2.obj U := by
  subst hT
  cases hZ
  cases hp
  rfl

/-- The base point only depends on the chart morphism up to equality. -/
theorem basePoint_heq {UK Ut Uw : BigFppfOver B S hS} (g : Ut ⟶ UK) {h h' : Uw ⟶ UK} (hh : h = h')
    {U' : BigFppfOver B S hS} (c : U' ⟶ Ut) (a : U' ⟶ Uw) (hca : c ≫ g = a ≫ h)
    (hca' : c ≫ g = a ≫ h') :
    (basePoint g h c a hca).app (Opposite.op U') (𝟙 U') ≍
      (basePoint g h' c a hca').app (Opposite.op U') (𝟙 U') := by
  subst hh
  rfl

theorem mem_iff_of_baseChange_eq {UK Ut Uw : BigFppfOver B S hS} (g : Ut ⟶ UK) (h : Uw ⟶ UK)
    (u : UK ⟶ Uw) (hk : u ≫ h = 𝟙 UK) (z : HilbertFamily (schemeSpaceMap g) (chartOf h))
    (zD : HilbertFamily (schemeSpaceMap g) (chartOf (𝟙 UK)))
    (hx : (⟨yoneda.map h, z⟩ : HilbertFamilyOver (schemeSpaceMap g) Uw).baseChange u =
      ⟨yoneda.map (𝟙 UK), zD⟩)
    (U' : BigFppfOver B S hS) (c : U' ⟶ Ut) (a : U' ⟶ UK) (hca : c ≫ g = a ≫ 𝟙 UK) :
    (basePoint g (𝟙 UK) c a hca).app (Opposite.op U') (𝟙 U') ∈ zD.Z.obj (Opposite.op U') ↔
      (basePoint g h c (a ≫ u) (by rw [hca, Category.assoc, hk])).app (Opposite.op U') (𝟙 U') ∈
        z.Z.obj (Opposite.op U') := by
  have hca' : c ≫ g = a ≫ (u ≫ h) := by rw [hk]; exact hca
  rw [← mem_baseChange_iff g h u z U' c a hca']
  symm
  refine mem_congr (schemeSpaceMap g) (T1 := CostructuredArrow.mk (yoneda.map u ≫ yoneda.map h))
    (T2 := chartOf (𝟙 UK)) ?_ (HilbertFamilyOver.family_Z_heq hx) ?_
  · show CostructuredArrow.mk (yoneda.map u ≫ yoneda.map h) = CostructuredArrow.mk (yoneda.map (𝟙 UK))
    rw [← Functor.map_comp, hk]
  · exact basePoint_heq g hk c a hca' hca

end Pts

/-- An affine étale surjective chart of a space which is quasi-compact over an object `U` of the
site with affine structure map. -/
theorem exists_affine_chart [CompactSpace S] {M : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hM : IsAlgebraicSpace B S hS M) {U : BigFppfOver B S hS} (q : M ⟶ yoneda.obj U)
    (hfp : Space.IsQuasiCompact B S hS q)
    (hU : IsAffineHom ((𝒯).map (Over.homMk U.hom : U ⟶ Over.mk (𝟙 (B.obj hS))))) :
    ∃ (Uw : BigFppfOver B S hS) (c : yoneda.obj Uw ⟶ M),
      IsAffine ((𝒯).obj Uw) ∧
      (MorphismProperty.inverseImage (@Surjective.{u} : MorphismProperty Scheme.{u}) 𝒯).presheaf c ∧
      Space.IsEtale B S hS c := by
  let t : U ⟶ Over.mk (𝟙 (B.obj hS)) := Over.homMk U.hom
  have hqc : Space.IsQuasiCompact B S hS (q ≫ yoneda.map t) :=
    Space.IsQuasiCompact.comp B S hS (isAlgebraicSpace_yoneda B S hS U)
      (isAlgebraicSpace_yoneda B S hS _) hfp (Space.isQuasiCompact_yoneda_map_of_isAffineHom B S hS t hU)
  obtain ⟨W, c, hW, hs, he⟩ := Space.exists_isAffine_isEtale_isSurjective_chart_of_isQuasiCompact
    B S hS hM _ hqc
  exact ⟨W, c, hW, hs, he⟩

end Chart

/-- A closed subscheme of `X` as an object of the site over `Spec ℤ`. -/
def closedObj (σ : Site k X) (hσ : ∀ I : X.IdealSheafData, σ.B.Contains I.subscheme)
    (I : X.IdealSheafData) : BigFppfOver σ.B integerBase σ.hZ :=
  BigFppfOver.mk σ.B integerBase σ.hZ (hσ I) (I.subschemeι ≫ f ≫ specToInt k)

/-- The inclusion of a closed subscheme of `X` as a morphism of the site. -/
def closedHom (σ : Site k X) (hσ : ∀ I : X.IdealSheafData, σ.B.Contains I.subscheme)
    (I : X.IdealSheafData) : closedObj f σ hσ I ⟶ σ.Tobj f :=
  BigFppfOver.homMk σ.B integerBase σ.hZ σ.hT (f ≫ specToInt k) I.subschemeι rfl

theorem dim_le_two_of_closedImmersion {Y Z : Scheme.{u}} (ι : Z ⟶ Y) [IsClosedImmersion ι]
    (h : topologicalKrullDim Y ≤ 2) : topologicalKrullDim Z ≤ 2 :=
  (ι.isClosedEmbedding.isInducing.topologicalKrullDim_le).trans h

/-- `tpow`-twist and `HI.tw`-twist have the same restricted Euler characteristic, which is the
three-term sum when `dim X ≤ 2`. -/
theorem chiRestrict_eq_chi (hdim : topologicalKrullDim X ≤ 2) (D : X.IdealSheafData) (n : ℤ) :
    chiRestrict (k := k) f D (HodgeRR.tpow H n) =
      KLOS.HI.chi (D.subschemeι ≫ f) ((Scheme.Modules.pullback D.subschemeι).obj (KLOS.HI.tw H n)) := by
  haveI : IsProper D.subschemeι := inferInstance
  haveI : IsProper (D.subschemeι ≫ f) := MorphismProperty.comp_mem _ _ _ this ‹IsProper f›
  have e : KLOS.HI.tw H n ≅ HodgeRR.tpow H n :=
    Stacks.SheafOfModules.Invertible.tensorProductLeftUnitor _ _ (HodgeRR.tpow H n)
  have hc := isCoherent_pullback_invertible D (HodgeRR.tpow H n)
  have hdD : topologicalKrullDim D.subscheme ≤ 2 := dim_le_two_of_closedImmersion D.subschemeι hdim
  unfold chiRestrict
  rw [AlgebraicGeometry.eulerCharacteristic_eq_finsum]
  unfold KLOS.HI.chi KLOS.HI.hh
  have hiso : ∀ j : ℕ, Module.finrank k (cohomologyOverField k (D.subschemeι ≫ f)
      ((Scheme.Modules.pullback D.subschemeι).obj (HodgeRR.tpow H n)) j) =
      Module.finrank k (cohomologyOverField k (D.subschemeι ≫ f)
      ((Scheme.Modules.pullback D.subschemeι).obj (KLOS.HI.tw H n)) j) := fun j =>
    finrank_cohomologyOverField_eq_of_iso _ _ ((Scheme.Modules.pullback D.subschemeι).mapIso e.symm) j
  simp_rw [hiso]
  refine finsum_eq_sum_of_support_subset _ ?_
  intro j hj
  simp only [Function.mem_support, ne_eq] at hj
  simp only [Finset.coe_range, Set.mem_Iio]
  by_contra h
  replace h := Nat.not_lt.1 h
  apply hj
  have hz := isZero_cohomologyOverField_of_topologicalKrullDim_le k (D.subschemeι ≫ f)
    ((Scheme.Modules.pullback D.subschemeι).obj (KLOS.HI.tw H n))
    (d := 2) (i := j) (by exact_mod_cast hdD) (by omega)
  have : Subsingleton (cohomologyOverField k (D.subschemeι ≫ f)
      ((Scheme.Modules.pullback D.subschemeι).obj (KLOS.HI.tw H n)) j) :=
    (ModuleCat.isZero_iff_subsingleton).1 hz
  simp [Module.finrank_zero_of_subsingleton]

/-- An étale surjective scheme over an algebraically closed field has a rational point. -/
theorem exists_section_of_etale_surjective {V : Scheme.{u}} {k : Type u} [Field k] [IsAlgClosed k]
    (p : V ⟶ Spec (.of k)) [Etale p] [Surjective p] : ∃ s : Spec (.of k) ⟶ V, s ≫ p = 𝟙 _ := by
  obtain ⟨x⟩ : Nonempty V := by
    obtain ⟨x, -⟩ := Surjective.surj (f := p) (Classical.arbitrary (Spec (.of k)))
    exact ⟨x⟩
  have : JacobsonSpace V := LocallyOfFiniteType.jacobsonSpace p
  obtain ⟨y, -, hy⟩ := nonempty_inter_closedPoints (X := V) ⟨x, Set.mem_univ x⟩
    isClosed_univ.isLocallyClosed
  exact ⟨pointOfClosedPoint p y hy, pointOfClosedPoint_comp p y hy⟩

/-- **Lifting `k`-points through an étale surjective chart** (`k = k̄`): the fibre product
`Spec k ×_M Uw` is a scheme of the site, étale and surjective over `Spec k`, hence has a
`k`-point. -/
theorem exists_lift_kpoint [IsAlgClosed k] (σ : Site k X)
    {M : (BigFppfOver σ.B integerBase σ.hZ)ᵒᵖ ⥤ Type u}
    (hM : IsAlgebraicSpace σ.B integerBase σ.hZ M) {Uw : BigFppfOver σ.B integerBase σ.hZ}
    (c : yoneda.obj Uw ⟶ M)
    (hcs : (MorphismProperty.inverseImage (@Surjective.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme σ.B integerBase σ.hZ)).presheaf c)
    (hce : Space.IsEtale σ.B integerBase σ.hZ c) (m : M.obj (Opposite.op σ.Kobj)) :
    ∃ u : σ.Kobj ⟶ Uw, c.app (Opposite.op σ.Kobj) u = m := by
  obtain ⟨V, β, r, hV⟩ := hcs.1 (yonedaEquiv.symm m)
  obtain ⟨rHom, rfl⟩ : ∃ rHom, yoneda.map rHom = r := ⟨_, Yoneda.fullyFaithful.map_preimage r⟩
  have hβs : Surjective ((BigFppfOver.toScheme σ.B integerBase σ.hZ).map β) :=
    hcs.2 _ _ β hV
  have hβe : Etale ((BigFppfOver.toScheme σ.B integerBase σ.hZ).map β) :=
    (presheaf_etale_of_isEtale σ.B integerBase σ.hZ hce).2 _ _ β hV
  obtain ⟨s, hs⟩ := @exists_section_of_etale_surjective _ k _ _
    ((BigFppfOver.toScheme σ.B integerBase σ.hZ).map β) hβe hβs
  have hv : s ≫ σ.B.inclusion.map V.hom = σ.B.inclusion.map σ.Kobj.hom := by
    rw [← Over.w β, Functor.map_comp, ← Category.assoc]
    exact (congrArg (· ≫ σ.B.inclusion.map σ.Kobj.hom) hs).trans (Category.id_comp _)
  let s' : σ.Kobj ⟶ V := BigFppfOver.homOfCompEq σ.B integerBase σ.hZ (T := σ.Kobj) (W := V) s hv
  have hs' : s' ≫ β = 𝟙 σ.Kobj := by
    apply (BigFppfOver.toScheme σ.B integerBase σ.hZ).map_injective
    rw [Functor.map_comp]
    have e : (BigFppfOver.toScheme σ.B integerBase σ.hZ).map s' = s := by
      exact BigFppfOver.toScheme_map_homOfCompEq σ.B integerBase σ.hZ (T := σ.Kobj) (W := V) s hv
    rw [e]
    exact hs.trans (CategoryTheory.Functor.map_id (BigFppfOver.toScheme σ.B integerBase σ.hZ) σ.Kobj).symm
  refine ⟨s' ≫ rHom, ?_⟩
  have h1 : yoneda.map (s' ≫ rHom) ≫ c = yonedaEquiv.symm m := by
    rw [Functor.map_comp, Category.assoc, hV.w, ← Category.assoc, ← Functor.map_comp, hs',
      CategoryTheory.Functor.map_id, Category.id_comp]
  have h2 := yonedaEquiv_comp (yoneda.map (s' ≫ rHom)) c
  rw [h1, Equiv.apply_symm_apply, yonedaEquiv_yoneda_map] at h2
  exact h2.symm

/-- **`k`-points of `Hilb` from divisors.** A closed subscheme `D` of `X` with the right Hilbert
polynomial is a `k`-point of the Hilbert functor, i.e. a family over the identity point whose
closed subspace is the (functor of points of the) closed subscheme `D`. -/
theorem exists_hilbertFamily_of_divisor [IsAlgClosed k] (σ : Site k X)
    (hσ : ∀ I : X.IdealSheafData, σ.B.Contains I.subscheme)
    (hdim : topologicalKrullDim X ≤ 2) (hH : Stacks.Ample.IsAmple X H) {p : Polynomial ℚ} {P' : ℤ → ℤ}
    (hP : ∀ m : ℤ, p.eval (m : ℚ) = (P' m : ℚ))
    (D : X.IdealSheafData) (hD : IsEffectiveCartierDivisor D)
    (hchi : ∀ n : ℤ, chiRestrict (k := k) f D (HodgeRR.tpow H n) = P' n) :
    ∃ z : HilbertFamily (schemeSpaceMap (σ.fobj f)) (chartOf (𝟙 σ.Kobj)),
      (⟨yoneda.map (𝟙 σ.Kobj), z⟩ : HilbertFamilyOver (schemeSpaceMap (σ.fobj f)) σ.Kobj) ∈
        (σ.hilbFunctor f H P').obj (Opposite.op σ.Kobj) ∧
      ∀ (T' : BigFppfOver σ.B integerBase σ.hZ) (c : T' ⟶ σ.Tobj f) (a : T' ⟶ σ.Kobj)
        (hca : c ≫ σ.fobj f = a ≫ 𝟙 _),
        (basePoint (σ.fobj f) (𝟙 σ.Kobj) c a hca).app (Opposite.op T') (𝟙 T') ∈
            z.Z.obj (Opposite.op T') ↔
          ∃ l : (BigFppfOver.toScheme σ.B integerBase σ.hZ).obj T' ⟶ D.subscheme,
            l ≫ D.subschemeι = (BigFppfOver.toScheme σ.B integerBase σ.hZ).map c := by
  have hi : IsClosedImmersion ((BigFppfOver.toScheme σ.B integerBase σ.hZ).map (closedHom f σ hσ D)) :=
    (inferInstance : IsClosedImmersion D.subschemeι)
  have hcomp : (BigFppfOver.toScheme σ.B integerBase σ.hZ).map (closedHom f σ hσ D ≫ σ.fobj f) =
      D.subschemeι ≫ f := rfl
  have hfl : Flat ((BigFppfOver.toScheme σ.B integerBase σ.hZ).map (closedHom f σ hσ D ≫ σ.fobj f)) := by
    rw [hcomp]; exact flat_to_field _
  have hpr : IsProper ((BigFppfOver.toScheme σ.B integerBase σ.hZ).map (closedHom f σ hσ D ≫ σ.fobj f)) := by
    rw [hcomp]
    haveI : IsProper D.subschemeι := inferInstance
    exact MorphismProperty.comp_mem _ _ _ this ‹IsProper f›
  have hfp : FinitePresentation ((BigFppfOver.toScheme σ.B integerBase σ.hZ).map (closedHom f σ hσ D ≫ σ.fobj f)) := by
    rw [hcomp]
    haveI : IsProper D.subschemeι := inferInstance
    haveI : IsProper (D.subschemeι ≫ f) := MorphismProperty.comp_mem _ _ _ this ‹IsProper f›
    haveI h1 : LocallyOfFiniteType (D.subschemeι ≫ f) := inferInstance
    haveI h2 : UniversallyClosed (D.subschemeι ≫ f) := inferInstance
    haveI h3 : IsSeparated (D.subschemeι ≫ f) := inferInstance
    haveI h4 : QuasiCompact (D.subschemeι ≫ f) := inferInstance
    haveI h5 : LocallyOfFinitePresentation (D.subschemeι ≫ f) := inferInstance
    haveI h6 : QuasiSeparated (D.subschemeι ≫ f) := inferInstance
    exact ⟨h5, h4, h6⟩
  obtain ⟨z, hz⟩ := exists_hilbertFamily_of_closedImmersion (σ.fobj f) (closedHom f σ hσ D) hi hfl hpr hfp
  refine ⟨z, ?_, ?_⟩
  · haveI : IsProper D.subschemeι := inferInstance
    haveI hpr' : IsProper ((BigFppfOver.toScheme σ.B integerBase σ.hZ).map
        (closedHom f σ hσ D ≫ σ.fobj f)) := hpr
    have hcomp' : (BigFppfOver.toScheme σ.B integerBase σ.hZ).map (closedHom f σ hσ D ≫ σ.fobj f) ≫
        (Iso.refl ((BigFppfOver.toScheme σ.B integerBase σ.hZ).obj σ.Kobj)).hom =
        D.subschemeι ≫ f := Category.comp_id _
    have hvan : ∀ (n : ℤ) (j : ℕ), 3 ≤ j →
        Module.finrank k (cohomologyOverField k
          ((BigFppfOver.toScheme σ.B integerBase σ.hZ).map (closedHom f σ hσ D ≫ σ.fobj f) ≫
            (Iso.refl ((BigFppfOver.toScheme σ.B integerBase σ.hZ).obj σ.Kobj)).hom)
          (closedTwist (Ut := σ.Tobj f) (Uz := closedObj f σ hσ D) H (closedHom f σ hσ D) n) j) = 0 := by
      intro n j hj
      have hdD : topologicalKrullDim D.subscheme ≤ 2 := dim_le_two_of_closedImmersion D.subschemeι hdim
      have hz0 := isZero_cohomologyOverField_of_topologicalKrullDim_le k (D.subschemeι ≫ f)
        ((Scheme.Modules.pullback D.subschemeι).obj (KLOS.HI.tw H n))
        (d := 2) (i := j) (by exact_mod_cast hdD) (by omega)
      have : Subsingleton (cohomologyOverField k (D.subschemeι ≫ f)
          ((Scheme.Modules.pullback D.subschemeι).obj (KLOS.HI.tw H n)) j) :=
        (ModuleCat.isZero_iff_subsingleton).1 hz0
      exact Module.finrank_zero_of_subsingleton (R := k) (M := cohomologyOverField k (D.subschemeι ≫ f)
        ((Scheme.Modules.pullback D.subschemeι).obj (KLOS.HI.tw H n)) j)
    have key := (family_mem_hilbertPolynomialHilbert_iff_chi (σ.fobj f)
      (σ.isFinitePresentation_fsp f) (K := k) (Iso.refl _) H P' (closedHom f σ hσ D) hi z hz hvan).2
    refine key (fun n => ?_)
    exact (hchi n).symm.trans (chiRestrict_eq_chi f H hdim D n)
  · intro T' c a hca
    have hZ := hz.Z_eq
    have hmem : ∀ x, x ∈ z.Z.obj (Opposite.op T') ↔
        ∃ y : (schemeSpace (closedObj f σ hσ D)).obj.obj (Opposite.op T'),
          (closedSubschemeMap (σ.fobj f) (closedHom f σ hσ D)).app (Opposite.op T') y = x := by
      intro x
      rw [hZ]
      exact Iff.rfl
    -- the first projection is an isomorphism
    have hfst : ∀ w : (yoneda.obj (σ.Tobj f)).obj (Opposite.op T'),
        (pullback.fst (schemeSpaceMap (σ.fobj f)).hom (idTest (UK := σ.Kobj)).hom).app (Opposite.op T')
          ((baseChangeIso (σ.fobj f)).hom.app (Opposite.op T') w) = w := by
      intro w
      have h : (baseChangeIso (σ.fobj f)).hom ≫
          pullback.fst (schemeSpaceMap (σ.fobj f)).hom (idTest (UK := σ.Kobj)).hom = 𝟙 _ := by
        simp [baseChangeIso]
      have h2 := ConcreteCategory.congr_hom (NatTrans.congr_app h (Opposite.op T')) w
      exact h2
    have hfst' : ∀ x : (schemeBaseChange (schemeSpaceMap (σ.fobj f)) (idTest (UK := σ.Kobj))).obj
        (Opposite.op T'), (baseChangeIso (σ.fobj f)).hom.app (Opposite.op T')
          ((pullback.fst (schemeSpaceMap (σ.fobj f)).hom (idTest (UK := σ.Kobj)).hom).app
            (Opposite.op T') x) = x := by
      intro x
      have h : pullback.fst (schemeSpaceMap (σ.fobj f)).hom (idTest (UK := σ.Kobj)).hom ≫
          (baseChangeIso (σ.fobj f)).hom = 𝟙 _ := by
        simp [baseChangeIso]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app h (Opposite.op T')) x
    have hp1 : (pullback.fst (schemeSpaceMap (σ.fobj f)).hom (idTest (UK := σ.Kobj)).hom).app
        (Opposite.op T') ((basePoint (σ.fobj f) (𝟙 σ.Kobj) c a hca).app (Opposite.op T') (𝟙 T')) =
        yonedaEquiv (yoneda.map c) := by
      have := yonedaEquiv_comp (basePoint (σ.fobj f) (𝟙 σ.Kobj) c a hca)
        (pullback.fst (schemeSpaceMap (σ.fobj f)).hom (idTest (UK := σ.Kobj)).hom)
      have e : (basePoint (σ.fobj f) (𝟙 σ.Kobj) c a hca).app (Opposite.op T') (𝟙 T') =
          yonedaEquiv (basePoint (σ.fobj f) (𝟙 σ.Kobj) c a hca) := rfl
      rw [e]
      refine this.symm.trans ?_
      congr 1
      exact pullback.lift_fst _ _ _
    refine (hmem _).trans ?_
    constructor
    · rintro ⟨y, hy⟩
      have h1 := congrArg (fun x => (pullback.fst (schemeSpaceMap (σ.fobj f)).hom
        (idTest (UK := σ.Kobj)).hom).app (Opposite.op T') x) hy
      simp only at h1
      rw [hp1] at h1
      have h3 : y ≫ closedHom f σ hσ D = c :=
        (hfst ((schemeSpaceMap (closedHom f σ hσ D)).hom.app (Opposite.op T') y)).symm.trans
          (h1.trans (yonedaEquiv_yoneda_map c))
      refine ⟨(BigFppfOver.toScheme σ.B integerBase σ.hZ).map y, ?_⟩
      have := congrArg (BigFppfOver.toScheme σ.B integerBase σ.hZ).map h3
      exact ((BigFppfOver.toScheme σ.B integerBase σ.hZ).map_comp _ _).symm.trans this
    · rintro ⟨l, hl⟩
      have hv : l ≫ σ.B.inclusion.map (closedObj f σ hσ D).hom = σ.B.inclusion.map T'.hom := by
        have e := congrArg σ.B.inclusion.map (Over.w c)
        rw [Functor.map_comp] at e
        rw [← e]
        show l ≫ D.subschemeι ≫ f ≫ specToInt k = _
        rw [← Category.assoc, hl]
        rfl
      let y : T' ⟶ closedObj f σ hσ D :=
        BigFppfOver.homOfCompEq σ.B integerBase σ.hZ (T := T') (W := closedObj f σ hσ D) l hv
      have hy : y ≫ closedHom f σ hσ D = c := by
        apply (BigFppfOver.toScheme σ.B integerBase σ.hZ).map_injective
        rw [Functor.map_comp]
        have e : (BigFppfOver.toScheme σ.B integerBase σ.hZ).map y = l :=
          BigFppfOver.toScheme_map_homOfCompEq σ.B integerBase σ.hZ (T := T') (W := closedObj f σ hσ D) l hv
        rw [e]
        exact hl
      refine ⟨y, ?_⟩
      refine Eq.trans ?_ (hfst' _)
      exact congrArg (fun w => (baseChangeIso (σ.fobj f)).hom.app (Opposite.op T') w)
        (hy.trans ((yonedaEquiv_yoneda_map c).symm.trans hp1.symm))

/-- **Site-level chart.** For a big fppf site `σ` containing every closed subscheme of `X`, the
conclusion of `exists_hilbChart` holds with an integer-valued Hilbert polynomial `P'`.
Route: `exists_hilb` (`Hilb^{P'}` is an algebraic space `M`, f.p. over `k`), an affine étale chart
`Uw → M` (`exists_isAffine_isEtale_isSurjective_chart_of_isQuasiCompact`), the universal family over
`Uw`, `exists_idealSheaf_of_hilbertFamily`, `family_mem_hilbertPolynomialHilbert_iff_chi` for
`k`-points, lifting `k`-points through the étale surjective chart (`k = k̄`), and equality of closed
subschemes from their functors of points. -/
theorem exists_hilbChart_site [IsAlgClosed k] (σ : Site k X)
    (hσ : ∀ I : X.IdealSheafData, σ.B.Contains I.subscheme)
    (hdim : topologicalKrullDim X ≤ 2) (hH : Stacks.Ample.IsAmple X H) {p : Polynomial ℚ} {P' : ℤ → ℤ}
    (hP : ∀ m : ℤ, p.eval (m : ℚ) = (P' m : ℚ)) :
    ∃ (W : Scheme.{u}) (g : W ⟶ Spec (.of k)) (_ : LocallyOfFiniteType g) (_ : IsNoetherian W)
      (Z : (pullback f g).IdealSheafData)
      (_ : Flat (Z.subschemeι ≫ pullback.snd f g))
      (_ : LocallyOfFinitePresentation (Z.subschemeι ≫ pullback.snd f g)),
      ∀ D : X.IdealSheafData, IsEffectiveCartierDivisor D →
        (∀ n : ℤ, chiRestrict (k := k) f D (HodgeRR.tpow H n) = P' n) →
        ∃ (w : Spec (.of k) ⟶ W) (hw : w ≫ g = 𝟙 _), Z.comap (kpointInclusion f g w hw) = D := by
  have hrel := isRelativelyAmple_of_isAmple f H hH
  obtain ⟨M, e, q, hq, hM, hpr, hfp⟩ := σ.exists_hilb f H hP hrel
  haveI : CompactSpace (integerBase.{u} : Scheme.{u}) := by
    unfold integerBase; infer_instance
  obtain ⟨Uw, c, hUw, hcs, hce⟩ := exists_affine_chart (B := σ.B) (S := integerBase) (hS := σ.hZ)
    hM (U := σ.Kobj) q hfp.2.1 (by
      show IsAffineHom (Spec.map _)
      infer_instance)
  let x0 := e.hom.app (Opposite.op Uw) (ULift.up (c.app (Opposite.op Uw) (𝟙 Uw)))
  let x1 := ((σ.hilbFunctor f H P').ι).app (Opposite.op Uw) x0
  have key : ∀ x : HilbertFamilyOver (schemeSpaceMap (σ.fobj f)) Uw, ∃ (h : Uw ⟶ σ.Kobj)
      (z : HilbertFamily (schemeSpaceMap (σ.fobj f)) (chartOf h)), x = ⟨yoneda.map h, z⟩ := by
    rintro ⟨tb, z⟩
    obtain ⟨h, rfl⟩ : ∃ h : Uw ⟶ σ.Kobj, yoneda.map h = tb :=
      ⟨Yoneda.fullyFaithful.preimage tb, Yoneda.fullyFaithful.map_preimage _⟩
    exact ⟨h, z, rfl⟩
  obtain ⟨h, z, hz⟩ := key x1
  obtain ⟨Zid, hfl, hlfp, hZid⟩ := exists_idealSheaf_of_hilbertFamily (σ.fobj f) h z
  have hbase : c ≫ q = yoneda.map h := by
    apply yonedaEquiv.injective
    have h1 := congrArg (fun φ => (φ.app (Opposite.op Uw) (ULift.up (c.app (Opposite.op Uw) (𝟙 Uw)))).down) hq
    have e1 : yonedaEquiv (c ≫ q) = q.app (Opposite.op Uw) (c.app (Opposite.op Uw) (𝟙 Uw)) := rfl
    have e2 : yonedaEquiv x1.toBase = yonedaEquiv (yoneda.map h) := by rw [hz]; rfl
    refine e1.trans (Eq.trans ?_ e2)
    exact h1
  have hlfp' : Space.IsLocallyOfFinitePresentation σ.B integerBase σ.hZ (yoneda.map h) := by
    rw [← hbase]
    exact Space.isLocallyOfFinitePresentation_comp σ.B integerBase σ.hZ
      (isAlgebraicSpace_yoneda _ _ _ _) hM (isAlgebraicSpace_yoneda _ _ _ _) c q
      (Space.isLocallyOfFinitePresentation_of_isEtale _ _ _ hce) hfp.1
  have hlft : LocallyOfFiniteType ((BigFppfOver.toScheme σ.B integerBase σ.hZ).map h) := by
    haveI := lfp_of_isLocallyOfFinitePresentation_yoneda _ _ _ hlfp'
    infer_instance
  have hnoeth : IsNoetherian ((BigFppfOver.toScheme σ.B integerBase σ.hZ).obj Uw) := by
    haveI : IsLocallyNoetherian ((BigFppfOver.toScheme σ.B integerBase σ.hZ).obj Uw) :=
      @LocallyOfFiniteType.isLocallyNoetherian _ (Spec (.of k)) _ hlft inferInstance
    haveI := hUw
    exact { toIsLocallyNoetherian := inferInstance }
  refine ⟨(BigFppfOver.toScheme σ.B integerBase σ.hZ).obj Uw,
    (BigFppfOver.toScheme σ.B integerBase σ.hZ).map h, hlft, hnoeth, Zid, hfl, hlfp, ?_⟩
  intro D hD hchi
  obtain ⟨zD, hzD, hpt⟩ := exists_hilbertFamily_of_divisor f H σ hσ hdim hH hP D hD hchi
  let xD : (σ.hilbFunctor f H P').toFunctor.obj (Opposite.op σ.Kobj) := ⟨_, hzD⟩
  obtain ⟨u, hu⟩ := exists_lift_kpoint σ hM c hcs hce (e.inv.app (Opposite.op σ.Kobj) xD).down
  have hx : (hilbertPresheaf (schemeSpaceMap (σ.fobj f))).map u.op x1 =
      (⟨yoneda.map (𝟙 σ.Kobj), zD⟩ : HilbertFamilyOver (schemeSpaceMap (σ.fobj f)) σ.Kobj) := by
    have n1 : c.app (Opposite.op σ.Kobj) u = M.map u.op (c.app (Opposite.op Uw) (𝟙 Uw)) := by
      have := NatTrans.naturality_apply c u.op (𝟙 Uw)
      simpa using this
    have n2 : (σ.hilbFunctor f H P').toFunctor.map u.op x0 =
        e.hom.app (Opposite.op σ.Kobj) (ULift.up (c.app (Opposite.op σ.Kobj) u)) := by
      rw [n1]
      exact (NatTrans.naturality_apply (D := Type (u + 1)) e.hom u.op
        (show (M ⋙ uliftFunctor.{u + 1, u}).obj (Opposite.op Uw) from
          ULift.up (c.app (Opposite.op Uw) (𝟙 Uw)))).symm
    have n3 : (σ.hilbFunctor f H P').toFunctor.map u.op x0 = xD := by
      rw [n2, hu]
      exact congrArg (fun φ => φ xD) (congrArg (fun ψ => ConcreteCategory.hom (ψ.app (Opposite.op σ.Kobj))) e.inv_hom_id)
    have n4 := NatTrans.naturality_apply (D := Type (u + 1)) (σ.hilbFunctor f H P').ι u.op x0
    rw [n3] at n4
    exact n4.symm
  have hx' : (⟨yoneda.map h, z⟩ : HilbertFamilyOver (schemeSpaceMap (σ.fobj f)) Uw).baseChange u =
      ⟨yoneda.map (𝟙 σ.Kobj), zD⟩ := by rw [← hz]; exact hx
  have hk : u ≫ h = 𝟙 σ.Kobj := by
    have := congrArg HilbertFamilyOver.toBase hx'
    apply Yoneda.fullyFaithful.map_injective
    show yoneda.map (u ≫ h) = yoneda.map (𝟙 _)
    rw [Functor.map_comp]
    exact this
  have hw : (BigFppfOver.toScheme σ.B integerBase σ.hZ).map u ≫ (BigFppfOver.toScheme σ.B integerBase σ.hZ).map h = 𝟙 _ := by rw [← (BigFppfOver.toScheme σ.B integerBase σ.hZ).map_comp, hk, (BigFppfOver.toScheme σ.B integerBase σ.hZ).map_id]
  refine ⟨(BigFppfOver.toScheme σ.B integerBase σ.hZ).map u, hw, ?_⟩
  -- functor-of-points comparison
  have KEY : ∀ (T' : BigFppfOver σ.B integerBase σ.hZ) (c' : T' ⟶ σ.Tobj f),
      (∃ l : (BigFppfOver.toScheme σ.B integerBase σ.hZ).obj T' ⟶ D.subscheme, l ≫ D.subschemeι = (BigFppfOver.toScheme σ.B integerBase σ.hZ).map c') ↔
      ∃ l : (BigFppfOver.toScheme σ.B integerBase σ.hZ).obj T' ⟶ Zid.subscheme, l ≫ Zid.subschemeι = (BigFppfOver.toScheme σ.B integerBase σ.hZ).map c' ≫ kpointInclusion f ((BigFppfOver.toScheme σ.B integerBase σ.hZ).map h) ((BigFppfOver.toScheme σ.B integerBase σ.hZ).map u) hw := by
    intro T' c'
    have hca : c' ≫ σ.fobj f = (c' ≫ σ.fobj f) ≫ 𝟙 _ := by simp
    rw [← hpt T' c' (c' ≫ σ.fobj f) hca,
      mem_iff_of_baseChange_eq (σ.fobj f) h u hk z zD hx' T' c' (c' ≫ σ.fobj f) hca,
      hZid T' c' ((c' ≫ σ.fobj f) ≫ u) (by rw [Category.assoc, hk]; simp)]
    have hl : ∀ pr, pullback.lift ((BigFppfOver.toScheme σ.B integerBase σ.hZ).map c')
        ((BigFppfOver.toScheme σ.B integerBase σ.hZ).map ((c' ≫ σ.fobj f) ≫ u)) pr =
        (BigFppfOver.toScheme σ.B integerBase σ.hZ).map c' ≫
          kpointInclusion f ((BigFppfOver.toScheme σ.B integerBase σ.hZ).map h)
            ((BigFppfOver.toScheme σ.B integerBase σ.hZ).map u) hw := by
      intro pr
      apply pullback.hom_ext
      · erw [pullback.lift_fst, Category.assoc]
        unfold kpointInclusion
        erw [pullback.lift_fst, Category.comp_id]
      · erw [pullback.lift_snd, Category.assoc]
        unfold kpointInclusion
        erw [Category.assoc, pullback.lift_snd]
        rw [Functor.map_comp, Functor.map_comp]
        rfl
    constructor <;> rintro ⟨l, hl'⟩
    · exact ⟨l, hl'.trans (hl _)⟩
    · exact ⟨l, hl'.trans (hl _).symm⟩
  refine idealSheaf_eq_of_factors _ _ ?_ ?_
  · exact (factors_comap_iff Zid _ D.subschemeι).2
      ((KEY (closedObj f σ hσ D) (closedHom f σ hσ D)).1 ⟨𝟙 _, Category.id_comp _⟩)
  · exact (factors_comap_iff Zid _ _).1 ⟨𝟙 _, Category.id_comp _⟩ |> fun hh =>
      (KEY (closedObj f σ hσ (Zid.comap _)) (closedHom f σ hσ (Zid.comap _))).2 hh


/-- `exists_hilbChart` with the ampleness hypothesis. -/
theorem exists_hilbChart_of_isAmple [IsAlgClosed k] (hdim : topologicalKrullDim X ≤ 2) (hH : Scheme.Modules.IsAmple X H)
    (P : Polynomial ℚ) :
    ∃ (W : Scheme.{u}) (g : W ⟶ Spec (.of k)) (_ : LocallyOfFiniteType g) (_ : IsNoetherian W)
      (Z : (pullback f g).IdealSheafData)
      (_ : Flat (Z.subschemeι ≫ pullback.snd f g))
      (_ : LocallyOfFinitePresentation (Z.subschemeι ≫ pullback.snd f g)),
      ∀ D : X.IdealSheafData, IsEffectiveCartierDivisor D →
        (∀ n : ℤ, (chiRestrict (k := k) f D (HodgeRR.tpow H n) : ℚ) = P.eval (n : ℚ)) →
        ∃ (w : Spec (.of k) ⟶ W) (hw : w ≫ g = 𝟙 _), Z.comap (kpointInclusion f g w hw) = D := by
  classical
  by_cases hex : ∃ D : X.IdealSheafData, IsEffectiveCartierDivisor D ∧
      ∀ n : ℤ, (chiRestrict (k := k) f D (HodgeRR.tpow H n) : ℚ) = P.eval (n : ℚ)
  · obtain ⟨D₀, -, hD₀⟩ := hex
    -- a site containing `Spec ℤ`, `Spec k`, `X` and all closed subschemes of `X`
    obtain ⟨σ⟩ : Nonempty (Σ σ : Site k X, PLift (∀ I : X.IdealSheafData, σ.B.Contains I.subscheme)) := by
      let S₀ : Set Scheme.{u} := {integerBase, Spec (.of k), X} ∪ Set.range fun I : X.IdealSheafData => I.subscheme
      have : Small.{u} S₀ := by
        have : Small.{u} (Set.range fun I : X.IdealSheafData => I.subscheme) := inferInstance
        have : Small.{u} ({integerBase, Spec (.of k), X} : Set Scheme.{u}) := inferInstance
        exact small_union _ _
      obtain ⟨B, hB⟩ := BigFppfSite.exists_containing S₀
      exact ⟨⟨⟨B, hB _ (by simp [S₀]), hB _ (by simp [S₀]), hB _ (by simp [S₀])⟩,
        ⟨fun I => hB _ (Or.inr ⟨I, rfl⟩)⟩⟩⟩
    have hamp := (Stacks.AmpleBridge.isAmple_iff_isAmple X H).mpr hH
    obtain ⟨W, g, h1, h2, Z, h3, h4, h5⟩ := exists_hilbChart_site f H σ.1 σ.2.down hdim hamp
      (p := P) (P' := fun n => chiRestrict (k := k) f D₀ (HodgeRR.tpow H n)) (fun m => (hD₀ m).symm)
    refine ⟨W, g, h1, h2, Z, h3, h4, fun D hD hchi => h5 D hD fun n => ?_⟩
    have := (hchi n).trans (hD₀ n).symm
    exact_mod_cast this
  · refine ⟨Spec (.of k), 𝟙 _, inferInstance, inferInstance, ⊥, ?_, ?_, fun D hD hchi => ?_⟩
    · haveI : IsIso (⊥ : (pullback f (𝟙 (Spec (.of k)))).IdealSheafData).subschemeι := inferInstance
      infer_instance
    · haveI : IsIso (⊥ : (pullback f (𝟙 (Spec (.of k)))).IdealSheafData).subschemeι := inferInstance
      infer_instance
    · exact (hex ⟨D, hD, hchi⟩).elim

end Site
end KLOS.Descent.Lnt.G3
end
