module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.RelPicR2_L2Pt
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.JacobianSurjection
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.PoincareSectionPoints
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.CurveHomSteps
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.BaseChangeAbelian

set_option maxSynthPendingDepth 3

/-!
# Sub-lemma F-a(i): a `CurveAJ` of a pointed curve covering the generic fibre of an abelian scheme

See `exists_fieldCover`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  KLOS.Neron KLOS.Neron.Spec Stacks.PicardFunctor
open scoped CategoryTheory.MonObj

universe u

namespace KLOS.Descent

/-- **Albanese property of a `CurveAJ`.**  For a pointed smooth projective geometrically irreducible
curve over a field of characteristic `0` there is Abel–Jacobi data `G : CurveAJ f` (the Jacobian
`curveAJPt`) together with a pointed morphism `AJ : C ⟶ G.J` through which every pointed morphism to
an abelian variety factors by a homomorphism. -/
theorem exists_curveAJ_albanese (F : Type u) [Field F] [CharZero F]
    (C : Scheme.{u}) (f : C ⟶ Spec (.of F)) [IsCurve F f] [IsProper f] [Smooth f]
    [GeometricallyIrreducible f] [IsProjectiveVariety F f]
    (hdim : topologicalKrullDim C ≤ 1) (σ : Spec (.of F) ⟶ C) (hσ : σ ≫ f = 𝟙 _) :
    ∃ (G : CurveAJ f) (AJ : Over.mk f ⟶ G.J), Over.homMk σ (by simpa using hσ) ≫ AJ = η[G.J] ∧
        ∀ (A : Over (Spec (.of F))) [GrpObj A] [IsCommMonObj A] [IsAbelianVariety F A]
          (φ : Over.mk f ⟶ A), Over.homMk σ (by simpa using hσ) ≫ φ = η[A] →
          ∃ h : G.J ⟶ A, IsMonHom h ∧ AJ ≫ h = φ := by
  obtain ⟨B, hX, hk, fb, rfl⟩ := KLOS.MordellWeil.Jacobian.exists_bigFppfSite_data f
  haveI := KLOS.MordellWeil.Jacobian.isRepresentable_picardFunctor B hX hk fb
  obtain ⟨h1, h2, h3⟩ := KLOS.MordellWeil.Jacobian.picardDegreeZero_proper_smooth_integral
    B hX hk fb σ hσ
  have hAV := isAbelianVariety_picardDegreeZero B hX hk fb σ hσ h1 h2 h3
  have hJ : IsAbelianVariety F (jacobianGrp B hX hk fb σ hσ).X :=
    { toIsProperVariety := inferInstanceAs (IsProperVariety F
        (picardDegreeZeroSubgroup B hX hk fb σ hσ).carrier.X.hom)
      toGeometricallyIntegral := inferInstanceAs (GeometricallyIntegral
        (picardDegreeZeroSubgroup B hX hk fb σ hσ).carrier.X.hom) }
  have hcont : ∀ {L : Type u} [Field L] (φ : F →+* L), EssFT φ →
      B.Contains (Spec (CommRingCat.of L)) := fun {L} _ φ hφ => by
    letI := φ.toAlgebra
    haveI : Algebra.EssFiniteType F L := hφ
    exact Pointed.contains_spec_of_essFiniteType B hk L
  have : SmoothOfRelativeDimension 1 (B.inclusion.map fb) :=
    AlgebraicGeometry.smoothOfRelativeDimension_one_of_isCurve F _
  have : Smooth (jacobianGrp B hX hk fb σ hσ).X.hom := h2
  have : IsCommMonObj (jacobianGrp B hX hk fb σ hσ).X :=
    isCommMonObj_of_isProper_of_geometricallyIntegral _
  obtain ⟨e⟩ := KLOS.MordellWeil.Jacobian.exists_iso_functorZero B hX hk fb σ hσ
  obtain ⟨-, h0, hu⟩ := KLOS.AV.jacobian_albanese (B.inclusion.map fb)
    (Stacks.RigidifiedPicard.topologicalKrullDim_fiber_le_one_of_isCurve F _) σ hσ e hdim
  refine ⟨Pointed.curveAJPt B hX hk fb σ hσ hJ hcont,
    KLOS.AV.abelJacobi (B.inclusion.map fb) (Stacks.RigidifiedPicard.topologicalKrullDim_fiber_le_one_of_isCurve F _)
      σ hσ e, h0, fun A _ _ _ φ hφ => ?_⟩
  obtain ⟨h, ⟨hh, hh'⟩, -⟩ := hu A φ hφ
  exact ⟨h, hh, hh'⟩

/-- The base change to `K = Frac A` of an abelian scheme over `Spec A` is an abelian variety. -/
theorem isAbelianVariety_baseChange_fractionRing {A : Type u} [CommRing A]
    (J : Over (Spec (CommRingCat.of A))) [GrpObj J] [IsCommMonObj J] [IsAbelianScheme J]
    (K : Type u) [Field K] [Algebra A K] [IsFractionRing A K] :
    IsAbelianVariety K ((Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap A K)))).obj J) := by
  haveI : IsDomain A := Function.Injective.isDomain (algebraMap A K) (IsFractionRing.injective A K)
  haveI := isAbelianVariety_Jgen J
  let e : FractionRing A ≃ₐ[A] K := IsLocalization.algEquiv (nonZeroDivisors A) _ _
  let eiso : CommRingCat.of K ≅ CommRingCat.of (FractionRing A) :=
    e.symm.toRingEquiv.toCommRingCatIso
  let ε : Spec (CommRingCat.of (FractionRing A)) ⟶ Spec (CommRingCat.of K) := Spec.map eiso.hom
  haveI : IsIso ε := inferInstance
  have hε : ε ≫ Spec.map (CommRingCat.ofHom (algebraMap A K)) = genMap A := by
    rw [genMap, show ε = Spec.map eiso.hom from rfl, ← Spec.map_comp]
    congr 1
    ext a
    exact e.symm.commutes a
  obtain ⟨ψ, hψ, hψs⟩ := exists_iso_pullback J (genMap A)
    (Spec.map (CommRingCat.ofHom (algebraMap A K))) ε hε
  exact @isAbelianVariety_of_iso_base _ _ _ _ (Jgen J) _ _ _ ε _ ψ hψ hψs.symm _

/-- **F-a(i) (cover of the generic fibre by the Jacobian of a pointed curve, over `K = Frac A`).**
For an abelian scheme `J/Spec A`, `K` a fraction field of `A` of characteristic `0` and `J_K`: there
are a pointed smooth projective geometrically irreducible curve `(C, σ)/K`, its Abel–Jacobi data
`G : CurveAJ f` and a homomorphism `φ : G.J ⟶ J_K`, quasi-surjective on `K`-points
(`y ^ m ∈ φ(G.J(K))`).

Proof: a generating pointed curve `jj : C ⟶ J_K` (`exists_generating_curve`), the Albanese property
of `G = curveAJPt` (`exists_curveAJ_albanese`) gives `φ : G.J ⟶ J_K` which is surjective by the
generation property, and `KLOS.AV.exists_quasi_section_points` (any char-0 field) gives the
points-level quasi-section. -/
theorem exists_fieldCover {A : Type u} [CommRing A] (J : Over (Spec (CommRingCat.of A))) [GrpObj J]
    [IsCommMonObj J] [IsAbelianScheme J] (K : Type u) [Field K] [Algebra A K] [IsFractionRing A K]
    [CharZero K] :
    ∃ (C : Scheme.{u}) (f : C ⟶ Spec (CommRingCat.of K)) (_ : IsCurve K f) (_ : IsProper f)
      (_ : Smooth f) (_ : GeometricallyIrreducible f) (_ : IsProjectiveVariety K f)
      (σ : Spec (CommRingCat.of K) ⟶ C) (_ : σ ≫ f = 𝟙 _) (G : CurveAJ f)
      (φ : G.J ⟶ (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap A K)))).obj J)
      (_ : IsMonHom φ) (m : ℕ), 0 < m ∧
        ∀ y : PtsAt ((Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap A K)))).obj J) (RingHom.id K),
          ∃ x : PtsAt G.J (RingHom.id K), x ≫ φ = y ^ m := by
  classical
  set B := (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap A K)))).obj J with hB
  haveI : IsAbelianVariety K B := isAbelianVariety_baseChange_fractionRing J K
  haveI : Infinite K := inferInstance
  obtain ⟨C, f, h1, h2, h3, h4, h5, hdim, σ, hσ, jj, hjj, hgen⟩ :=
    KLOS.MordellWeil.JacSurj.exists_generating_curve K B
  haveI := h1; haveI := h2; haveI := h3; haveI := h4; haveI := h5
  obtain ⟨G, AJ, hAJ, hu⟩ := exists_curveAJ_albanese K C f hdim σ hσ
  obtain ⟨φ, hφ, hφjj⟩ := hu B jj hjj
  obtain ⟨D, gD, hD, p, i, hp, hi, hps, hic, hpi⟩ := KLOS.AV.exists_image G.J B φ
  have hsurj : Function.Surjective φ.left := by
    have hs : Function.Surjective i.left := by
      refine hgen D i hic (AJ ≫ p) ?_
      rw [Category.assoc, hpi, hφjj]
    rw [← hpi]
    simpa using hs.comp hps
  obtain ⟨m, hm, hqs⟩ := KLOS.AV.exists_quasi_section_points φ hsurj
  exact ⟨C, f, h1, h2, h3, h4, h5, σ, hσ, G, φ, hφ, m, hm, hqs⟩

end KLOS.Descent

end
