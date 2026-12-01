module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.Pless.Rep
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.CoreAux

set_option maxSynthPendingDepth 3

/-!
# `CurveAJ` for a curve without a point, from the point-free `Pic⁰` (site-level assembly)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  Stacks.PicardFunctor Opposite Stacks.SheafOfModules
open scoped CategoryTheory.MonObj

universe u

namespace KLOS.Neron.Spec.Pless

variable {K : Type u} [Field K] (B : BigFppfSite.{u}) {X : Scheme.{u}} (hX : B.Contains X)
  (hk : B.Contains (Spec (CommRingCat.of K))) (fb : B.obj hX ⟶ B.obj hk)
  [IsCurve K (B.inclusion.map fb)] [GeometricallyIrreducible (B.inclusion.map fb)]
  [Smooth (B.inclusion.map fb)] [IsProper (B.inclusion.map fb)]
  [IsProjectiveVariety K (B.inclusion.map fb)]

/-- A degree-zero class of `Pic(C_L)` gives a degree-zero point of the Picard functor. -/
theorem isDegZero_toPicardFunctorHom {L : Type u} [Field L] [Algebra K L]
    (hL : B.Contains (Spec (CommRingCat.of L)))
    (y : picardAt B hX hk fb (fieldObj B hk L hL))
    (hy : y ∈ picDegZero (fieldCurve B hX hk fb L hL)) :
    IsDegZero B hX hk fb (fieldObj B hk L hL)
      (toPicardFunctorHom B hX hk fb (fieldObj B hk L hL) y) := by
  intro L' _ _ hL' a _
  refine ⟨picardMap B hX hk fb a y,
    picDegZero_picardMap_fieldObj B hX hk fb hL hL' a y hy, ?_⟩
  exact toPicardFunctor_app_naturality B hX hk fb a y

variable {J : Over (Spec (CommRingCat.of K))} [GrpObj J]
  (Θ : ∀ T : BigFppfOver B (Spec (CommRingCat.of K)) hk,
    Additive (((Over.post (X := B.obj hk) B.inclusion).obj T) ⟶ J) ≃+
      degZeroSubgroup B hX hk fb T)

/-- The Abel–Jacobi map `Pic⁰(C_L) → J(L)` from the identification `Θ`. -/
def ajAdd {L : Type u} [Field L] (φ : K →+* L) (hL : B.Contains (Spec (CommRingCat.of L))) :
    letI := φ.toAlgebra
    picDegZero (extCurveπ (B.inclusion.map fb) φ) →+ Additive (PtsAt J φ) :=
  letI := φ.toAlgebra
  (Θ (fieldObj B hk L hL)).symm.toAddMonoidHom.comp
    (AddMonoidHom.codRestrict
      ((toPicardFunctorHom B hX hk fb (fieldObj B hk L hL)).comp
        (picDegZero (fieldCurve B hX hk fb L hL)).subtype)
      (degZeroSubgroup B hX hk fb (fieldObj B hk L hL))
      (fun x => isDegZero_toPicardFunctorHom B hX hk fb hL x.1 x.2))

theorem ajAdd_apply {L : Type u} [Field L] (φ : K →+* L)
    (hL : B.Contains (Spec (CommRingCat.of L))) (x : picDegZero (extCurveπ (B.inclusion.map fb) φ)) :
    letI := φ.toAlgebra
    ajAdd B hX hk fb Θ φ hL x = (Θ (fieldObj B hk L hL)).symm
      ⟨toPicardFunctorHom B hX hk fb (fieldObj B hk L hL) x.1,
        isDegZero_toPicardFunctorHom B hX hk fb hL x.1 x.2⟩ := rfl

theorem ajAdd_injective {L : Type u} [Field L] (φ : K →+* L)
    (hL : B.Contains (Spec (CommRingCat.of L))) :
    Function.Injective (ajAdd B hX hk fb Θ φ hL) := by
  letI := φ.toAlgebra
  intro x y hxy
  have h1 := (Θ (fieldObj B hk L hL)).symm.injective hxy
  have h2 := injective_toPicardFunctorHom_field B hX hk fb L hL (congrArg Subtype.val h1)
  exact Subtype.ext h2

theorem ajAdd_surjective {L : Type u} [Field L] (φ : K →+* L)
    (hL : B.Contains (Spec (CommRingCat.of L)))
    (hpt : ∃ σ : Spec (CommRingCat.of L) ⟶ extCurve (B.inclusion.map fb) φ,
      σ ≫ extCurveπ (B.inclusion.map fb) φ = 𝟙 _) :
    Function.Surjective (ajAdd B hX hk fb Θ φ hL) := by
  letI := φ.toAlgebra
  intro y
  obtain ⟨y0, hy0, e⟩ := (Θ (fieldObj B hk L hL) y).2 L hL (𝟙 _) hpt
  refine ⟨⟨y0, hy0⟩, ?_⟩
  rw [ajAdd_apply]
  refine ((Θ (fieldObj B hk L hL)).symm_apply_eq).2 (Subtype.ext ?_)
  exact e.trans (by
    change (picardFunctor B hX hk fb).map (𝟙 _).op _ = _
    simp)

theorem ajAdd_natural
    (hΘ : ∀ {T T' : BigFppfOver B (Spec (CommRingCat.of K)) hk} (a : T' ⟶ T)
        (ψ : Additive (((Over.post (X := B.obj hk) B.inclusion).obj T) ⟶ J)),
        (Θ T' (Additive.ofMul ((Over.post (X := B.obj hk) B.inclusion).map a ≫ ψ.toMul))).1 =
          (picardFunctor B hX hk fb).map a.op (Θ T ψ).1)
    {L L' : Type u} [Field L] [Field L'] (φ : K →+* L) (ρ : L →+* L')
    (φ' : K →+* L') (h : ρ.comp φ = φ') (hL : B.Contains (Spec (CommRingCat.of L)))
    (hL' : B.Contains (Spec (CommRingCat.of L')))
    (g : extCurve (B.inclusion.map fb) φ' ⟶ extCurve (B.inclusion.map fb) φ)
    (hg1 : g ≫ extCurveπ (B.inclusion.map fb) φ =
      extCurveπ (B.inclusion.map fb) φ' ≫ Spec.map (CommRingCat.ofHom ρ))
    (hg2 : g ≫ extCurveι (B.inclusion.map fb) φ = extCurveι (B.inclusion.map fb) φ')
    (x : picDegZero (extCurveπ (B.inclusion.map fb) φ))
    (x' : picDegZero (extCurveπ (B.inclusion.map fb) φ'))
    (hx : pullbackPicardHom g (x : (extCurve (B.inclusion.map fb) φ).picardGroup) = x') :
    ajAdd B hX hk fb Θ φ' hL' x' =
      Additive.ofMul (PtsAt.map J ρ h (ajAdd B hX hk fb Θ φ hL x).toMul) := by
  letI := φ.toAlgebra
  letI := φ'.toAlgebra
  have hG : Stacks.PicardFunctor.baseChangeMap B hX hk fb
      (KLOS.Neron.Spec.Pointed.gSite B hk (L := L) (L' := L') ρ h hL hL') = g := by
    refine pullback.hom_ext ?_ ?_
    · erw [hg2]
      simp [Stacks.PicardFunctor.baseChangeMap, extCurveι]
    · erw [hg1]
      simp [Stacks.PicardFunctor.baseChangeMap, KLOS.Neron.Spec.Pointed.gSite, extCurveπ]
  have hmap : PtsAt.map J ρ h ((ajAdd B hX hk fb Θ φ hL x).toMul) =
      (Over.post (X := B.obj hk) B.inclusion).map
        (KLOS.Neron.Spec.Pointed.gSite B hk (L := L) (L' := L') ρ h hL hL') ≫
        (ajAdd B hX hk fb Θ φ hL x).toMul :=
    Over.OverMorphism.ext rfl
  rw [hmap, ajAdd_apply]
  refine ((Θ (fieldObj B hk L' hL')).symm_apply_eq).2 (Subtype.ext ?_)
  have h1 := hΘ (KLOS.Neron.Spec.Pointed.gSite B hk (L := L) (L' := L') ρ h hL hL')
    (ajAdd B hX hk fb Θ φ hL x)
  have h2 : (Θ (fieldObj B hk L hL) (ajAdd B hX hk fb Θ φ hL x)).1 =
      toPicardFunctorHom B hX hk fb (fieldObj B hk L hL) x.1 := by
    rw [ajAdd_apply]
    exact congrArg Subtype.val ((Θ (fieldObj B hk L hL)).apply_symm_apply _)
  erw [h1, h2]
  have h3 := toPicardFunctor_app_naturality B hX hk fb
    (KLOS.Neron.Spec.Pointed.gSite B hk (L := L) (L' := L') ρ h hL hL') x.1
  have hxx : x'.1 = picardMap B hX hk fb
      (KLOS.Neron.Spec.Pointed.gSite B hk (L := L) (L' := L') ρ h hL hL') x.1 := by
    rw [← hx, ← hG, KLOS.Lsim.pullbackPicardHom_eq_schemePullbackClass]
  show toPicardFunctorHom B hX hk fb (fieldObj B hk L' hL') x'.1 = _
  exact (congrArg (toPicardFunctorHom B hX hk fb (fieldObj B hk L' hL')) hxx).trans h3

end KLOS.Neron.Spec.Pless

namespace KLOS.Neron.Spec.Pless

variable {K : Type u} [Field K] (B : BigFppfSite.{u}) {X : Scheme.{u}} (hX : B.Contains X)
  (hk : B.Contains (Spec (CommRingCat.of K))) (fb : B.obj hX ⟶ B.obj hk)
  [IsCurve K (B.inclusion.map fb)] [GeometricallyIrreducible (B.inclusion.map fb)]
  [Smooth (B.inclusion.map fb)] [IsProper (B.inclusion.map fb)]
  [IsProjectiveVariety K (B.inclusion.map fb)]
  {K' : Type u} [Field K'] [Algebra K K'] [FiniteDimensional K K']
  {X' : Scheme.{u}} (hX' : B.Contains X') (hk' : B.Contains (Spec (CommRingCat.of K')))
  (fb' : B.obj hX' ⟶ B.obj hk') (p : B.obj hX' ⟶ B.obj hX) (g : B.obj hk' ⟶ B.obj hk)
  (hg : B.inclusion.map g = Spec.map (CommRingCat.ofHom (algebraMap K K')))
  (hp : IsPullback (B.inclusion.map p) (B.inclusion.map fb') (B.inclusion.map fb)
    (B.inclusion.map g))
  [IsCurve K' (B.inclusion.map fb')] [GeometricallyIrreducible (B.inclusion.map fb')]
  [Smooth (B.inclusion.map fb')] [IsProper (B.inclusion.map fb')]
  [IsProjectiveVariety K' (B.inclusion.map fb')]
  (σ' : Spec (CommRingCat.of K') ⟶ X') (hσ' : σ' ≫ B.inclusion.map fb' = 𝟙 _)
  [(picardFunctor B hX' hk' fb').IsRepresentable]
  (htrans : ∀ (T : BigFppfOver B (Spec (CommRingCat.of K')) hk')
    (ξ : (picardFunctor B hX' hk' fb').obj (op T)) (t : (BigFppfOver.toScheme B _ hk').obj T),
    ∃ g, t ∈ curveNormalizedLocus B hX' hk' fb' σ' hσ' T
      ((translate B hX' hk' fb' g).hom.app (op T) ξ))

include hX' hk' fb' p g hg hp σ' hσ' htrans in
/-- **`CurveAJ` for a curve without a point**, from the point-free Jacobian (site-level). -/
theorem curveAJ_of_pless
    (hcont : ∀ {L : Type u} [Field L] (φ : K →+* L), EssFT φ →
      B.Contains (Spec (CommRingCat.of L))) :
    Nonempty (CurveAJ (B.inclusion.map fb)) := by
  obtain ⟨J, _, _, hJ, Θ, hΘ⟩ :=
    exists_abelianVariety_degZero B hX hk fb hX' hk' fb' p g hg hp σ' hσ' htrans
  refine ⟨{
    J := J
    grp := inferInstance
    comm := inferInstance
    abelian := hJ
    aj := fun {L} _ φ hφ =>
      { toFun := fun x => Additive.toMul (ajAdd B hX hk fb Θ φ (hcont φ hφ) (Multiplicative.toAdd x))
        map_one' := by
          show Additive.toMul (ajAdd B hX hk fb Θ φ (hcont φ hφ) 0) = 1
          rw [map_zero]; rfl
        map_mul' := fun x y => by
          show Additive.toMul (ajAdd B hX hk fb Θ φ (hcont φ hφ)
            (Multiplicative.toAdd x + Multiplicative.toAdd y)) = _
          rw [map_add]; rfl }
    aj_injective := fun {L} _ φ hφ x y hxy =>
      Multiplicative.toAdd.injective
        (ajAdd_injective B hX hk fb Θ φ (hcont φ hφ) (Additive.toMul.injective hxy))
    aj_surjective := fun {L} _ φ hφ hpt y =>
      let ⟨x, hx⟩ := ajAdd_surjective B hX hk fb Θ φ (hcont φ hφ) hpt (Additive.ofMul y)
      ⟨Multiplicative.ofAdd x, congrArg Additive.toMul hx⟩
    aj_natural := fun {L L'} _ _ φ hφ ρ φ' hφ' h g hg1 hg2 x x' hx =>
      congrArg Additive.toMul (ajAdd_natural B hX hk fb Θ hΘ φ ρ φ' h (hcont φ hφ)
        (hcont φ' hφ') g hg1 hg2 x x' hx) }⟩

end KLOS.Neron.Spec.Pless

end
