module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.CurveAJPointed
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.RelPicL3cPts
public import StacksFrontier.AlgebraicGeometry.Curves.GenusCurve.SeparableDegreeFibres
public import StacksFrontier.AlgebraicGeometry.PicardScheme.CurvePicard.JacobianDimension
public import StacksFrontier.AlgebraicGeometry.PicardScheme.CurvePicard.FieldPoints

set_option maxSynthPendingDepth 3

/-!
# The Jacobian of a pointed curve has dimension the genus (over any field)

`exists_curveAJ_of_point_dim`: as `exists_curveAJ_of_point`, with `dim J = genus C`.  Route: choose
the big fppf site to contain `Spec K̄` as well; then `J(K̄) ≃+ Pic⁰(C_K̄)` (`Pointed.ptsEquiv`) and
`Pic⁰(C_K̄) ≃+ A(K̄)` for the Jacobian `A` of `C_K̄` (StacksDraft, `dim A = genus C_K̄ = genus C`);
counting `ℓ`-torsion over the algebraically closed field `K̄` gives `dim J = dim A`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  Stacks.PicardFunctor Opposite Stacks.SheafOfModules
open scoped CategoryTheory.MonObj

universe u

namespace KLOS.Neron.Spec

open Pointed R2

/-- A big fppf site containing the curve, its base field and one further field. -/
theorem exists_bigFppfSite_data₃ {L : Type u} [Field L] {C : Scheme.{u}} (M : Type u) [Field M]
    (f : C ⟶ Spec (.of L)) :
    ∃ (B : BigFppfSite.{u}) (hX : B.Contains C) (hk : B.Contains (Spec (.of L)))
      (_ : B.Contains (Spec (.of M))) (fb : B.obj hX ⟶ B.obj hk), B.inclusion.map fb = f := by
  have : Small.{u} ({C, Spec (.of L), Spec (.of M)} : Set Scheme.{u}) := inferInstance
  obtain ⟨B, hB⟩ := BigFppfSite.exists_containing ({C, Spec (.of L), Spec (.of M)} : Set Scheme.{u})
  have hX : B.Contains C := hB _ (by simp)
  have hk : B.Contains (Spec (.of L)) := hB _ (by simp)
  have hM : B.Contains (Spec (.of M)) := hB _ (by simp)
  exact ⟨B, hX, hk, hM, B.inclusion.preimage (X := B.obj hX) (Y := B.obj hk) f,
    B.inclusion.map_preimage _⟩

/-- A group `G` with `Additive G ≃+ H` is `G ≃* Multiplicative H`. -/
def mulEquivOfAddEquiv {G H : Type*} [Group G] [AddCommGroup H] (e : Additive G ≃+ H) :
    G ≃* Multiplicative H where
  toFun x := Multiplicative.ofAdd (e (Additive.ofMul x))
  invFun y := Additive.toMul (e.symm (Multiplicative.toAdd y))
  left_inv x := by simp
  right_inv y := by simp
  map_mul' x y := by
    show Multiplicative.ofAdd (e (Additive.ofMul (x * y))) = _
    rw [ofMul_mul, map_add]; rfl

variable {K : Type u} [Field K] {C : Scheme.{u}}

section Dim

variable (B : BigFppfSite.{u}) {X : Scheme.{u}} (hX : B.Contains X)
  (hk : B.Contains (Spec (CommRingCat.of K))) (fb : B.obj hX ⟶ B.obj hk)
  [IsCurve K (B.inclusion.map fb)] [GeometricallyIrreducible (B.inclusion.map fb)]
  [Smooth (B.inclusion.map fb)] [IsProper (B.inclusion.map fb)]
  [IsProjectiveVariety K (B.inclusion.map fb)]
  (σ : Spec (CommRingCat.of K) ⟶ X) (hσ : σ ≫ B.inclusion.map fb = 𝟙 _)
  [(picardFunctor B hX hk fb).IsRepresentable]

/-- The Jacobian `jacobianGrp` of a pointed curve has dimension the genus (the part of
`exists_curveAJ_of_point_dim` that is independent of the `CurveAJ` packaging). -/
theorem jacobianGrp_dim_eq_genus [IsAbelianVariety K (jacobianGrp B hX hk fb σ hσ).X]
    (hM : B.Contains (Spec (CommRingCat.of (AlgebraicClosure K)))) :
    Stacks.Groupoids.abelianVarietyDimension (jacobianGrp B hX hk fb σ hσ).X =
      genus (B.inclusion.map fb) := by
  set J := (jacobianGrp B hX hk fb σ hσ).X with hJdef
  set J := (jacobianGrp B hX hk fb σ hσ).X with hJdef
  set M := AlgebraicClosure K with hMdef
  haveI : Smooth (fieldCurve B hX hk fb M hM) := inferInstanceAs (Smooth (pullback.snd _ _))
  have hdim := topologicalKrullDim_fieldCurve_le B hX hk fb M hM
  obtain ⟨A, _, hAV', eA, hAd⟩ := Stacks.Zeta.exists_jacobian_data_abelianVarietyDimension_eq_genus
    (k := M) (fieldCurve B hX hk fb M hM) hdim
  have hgen : genus (fieldCurve B hX hk fb M hM) = genus (B.inclusion.map fb) :=
    genus_eq_of_isPullback K M (algebraMap K M) _ _ _ (isPullback_fieldCurve B hX hk fb M hM)
  obtain ⟨ℓ, hℓ, hu⟩ := exists_prime_isUnit M
  have c1' := card_torsion_pts_algClosure J ℓ hu
  have c2' := card_torsion_ptsAt A ℓ hu
  let e1 : PtsAt J (algebraMap K M) ≃* Multiplicative (picardDegreeZero M
      (fieldCurve B hX hk fb M hM) (topologicalKrullDim_fieldCurve_le B hX hk fb M hM)) :=
    mulEquivOfAddEquiv (ptsEquiv B hX hk fb σ hσ M hM)
  let e2 : PtsAt A (RingHom.id M) ≃* Multiplicative (picardDegreeZero M
      (fieldCurve B hX hk fb M hM) (topologicalKrullDim_fieldCurve_le B hX hk fb M hM)) :=
    (MulEquiv.ofBijective (PtsAt.ofSection A (RingHom.id M)) (ofSection_id_bijective' A)).symm.trans
      (mulEquivOfAddEquiv eA)
  have h3 : Nat.card {x : PtsAt J (algebraMap K M) // x ^ ℓ = 1} =
      Nat.card {y : PtsAt A (RingHom.id M) // y ^ ℓ = 1} :=
    Nat.card_congr (Equiv.subtypeEquiv (e1.trans e2.symm).toEquiv (fun x => by
      change x ^ ℓ = 1 ↔ ((e1.trans e2.symm) x) ^ ℓ = 1
      rw [← map_pow, map_eq_one_iff _ (e1.trans e2.symm).injective]))
  rw [c1', c2'] at h3
  have h4 := Nat.pow_right_injective hℓ.two_le h3
  rw [hAd, hgen] at h4
  show Stacks.Groupoids.abelianVarietyDimension J = genus (B.inclusion.map fb)
  omega


end Dim

/-- The dimension of the Jacobian of a pointed smooth projective geometrically connected curve is
its genus. -/
theorem exists_curveAJ_of_point_dim (f : C ⟶ Spec (CommRingCat.of K))
    (h1 : SmoothOfRelativeDimension 1 f) (h2 : IsProjectiveMorphism f)
    (h3 : KLOS.Neron.GeomConnectedFibres f)
    (σ : Spec (CommRingCat.of K) ⟶ C) (hσ : σ ≫ f = 𝟙 _) :
    ∃ G : CurveAJ f, Stacks.Groupoids.abelianVarietyDimension G.J = genus f := by
  obtain ⟨c1, c2, c3, c4, c5⟩ := KLOS.MordellWeil.curve_instances K C f h1 h2 h3
  obtain ⟨B, hX, hk, hM, fb, rfl⟩ := exists_bigFppfSite_data₃ (AlgebraicClosure K) f
  haveI := KLOS.MordellWeil.Jacobian.isRepresentable_picardFunctor B hX hk fb
  obtain ⟨p1, p2, p3⟩ := KLOS.MordellWeil.Jacobian.picardDegreeZero_proper_smooth_integral
    B hX hk fb σ hσ
  have hAV := isAbelianVariety_picardDegreeZero B hX hk fb σ hσ p1 p2 p3
  have hJ : IsAbelianVariety K (jacobianGrp B hX hk fb σ hσ).X :=
    { toIsProperVariety := inferInstanceAs (IsProperVariety K
        (picardDegreeZeroSubgroup B hX hk fb σ hσ).carrier.X.hom)
      toGeometricallyIntegral := inferInstanceAs (GeometricallyIntegral
        (picardDegreeZeroSubgroup B hX hk fb σ hσ).carrier.X.hom) }
  have hcont : ∀ {L : Type u} [Field L] (φ : K →+* L), EssFT φ →
      B.Contains (Spec (CommRingCat.of L)) := fun {L} _ φ hφ => by
    letI := φ.toAlgebra
    haveI : Algebra.EssFiniteType K L := hφ
    exact contains_spec_of_essFiniteType B hk L
  refine ⟨{
    J := (jacobianGrp B hX hk fb σ hσ).X
    grp := inferInstance
    comm := isCommMonObj_of_isProper_of_geometricallyIntegral _
    abelian := hJ
    aj := fun {L} _ φ hφ => ajHom B hX hk fb σ hσ φ (hcont φ hφ)
    aj_injective := fun {L} _ φ hφ x y hxy =>
      Multiplicative.toAdd.injective ((ajEquiv B hX hk fb σ hσ φ (hcont φ hφ)).injective
        (Additive.toMul.injective hxy))
    aj_surjective := fun {L} _ φ hφ _ y =>
      ⟨Multiplicative.ofAdd ((ajEquiv B hX hk fb σ hσ φ (hcont φ hφ)).symm (Additive.ofMul y)),
        by
          change Additive.toMul (ajEquiv B hX hk fb σ hσ φ (hcont φ hφ)
            ((ajEquiv B hX hk fb σ hσ φ (hcont φ hφ)).symm (Additive.ofMul y))) = y
          rw [AddEquiv.apply_symm_apply]; rfl⟩
    aj_natural := fun {L L'} _ _ φ hφ ρ φ' hφ' h g hg1 hg2 x x' hx =>
      ajEquiv_natural B hX hk fb σ hσ φ ρ φ' h (hcont φ hφ) (hcont φ' hφ') g hg1 hg2 x x' hx },
    ?_⟩
  exact jacobianGrp_dim_eq_genus B hX hk fb σ hσ hM

end KLOS.Neron.Spec

end
