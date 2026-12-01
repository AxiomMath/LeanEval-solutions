module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Points
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.WeilIso
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.GenericAV
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.NeronExtend
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Weak.Spreading.Restrict
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Weak.Spreading.CommSpread
public import StacksFrontier.AlgebraicGeometry.GroupScheme.AbelianSchemeFirstCohomologyGenericPoint

set_option maxSynthPendingDepth 3

/-!
# Weil's extension theorem and the Néron mapping property (EXTERNAL inputs for `neron_iso_of_generic`)

* `weil_iso_of_pts` (EXTERNAL **(W)**, field level);
* `neron_extend_hom` (EXTERNAL **(N)**, Néron mapping property of abelian schemes over a Dedekind
  domain);
* `isAbelianVariety_generic` (generic fibre of an abelian scheme is an abelian variety).
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open KLOS.Neron.Spec (PtsAt)
open KLOS.MordellWeil.Weak.Spreading

universe u

namespace KLOS.Neron.Spec

section W

/-- **(W) Weil's theorem: natural group isomorphisms on points of abelian varieties come
from isomorphisms.**  PROVED (in `WeilCore`, `WeilGeneric`, `WeilIso`) from the single EXTERNAL
rational-map extension theorem `weil_extend_rational`; the intended proof below is what is
formalized.  Let `J, J'` be abelian varieties over a field `K` and let
`θ_L : J(L) ≃* J'(L)` be group isomorphisms for all fields `φ : K → L`, natural in `L`.  Then there
is an isomorphism of group schemes `Θ : J ≅ J'` over `K` inducing `θ_L` on `L`-points.

References: Bosch–Lütkebohmert–Raynaud, *Néron models*, 4.4/1 (Weil: a rational map from a smooth
variety to a group scheme is defined in codimension one hence, for abelian varieties, everywhere);
Milne, *Abelian varieties*, Thm 3.2 (rational maps into abelian varieties) and Cor. 3.6 (rigidity:
a morphism of abelian varieties preserving `0` is a homomorphism; here `KLOS.AV.isMonHom_of_unit_comp`).

Intended proof: take `L = K(J)` and `φ : K → K(J)` the inclusion; the generic point `η ∈ J(K(J))`
is sent by `θ` to `θ η ∈ J'(K(J))`, i.e. a rational map `J ⇢ J'`, which by Weil's theorem is a
morphism `Θ`.  After composing with a translation, `Θ` preserves `0` (its value at the unit section
is taken care of by naturality along `K(J) ⊇ K`-points and `θ` being a homomorphism), hence is a
homomorphism by rigidity.  For a point `x ∈ J(L)` choose a field `M ⊇ L ⊗ K(J)`-compositum; writing
`x = (x · η) · η⁻¹` with `η, x·η` points over `M` lying over the generic point of `J`, naturality and
the homomorphism property give `θ x = Θ(x)`.  The same applies to `θ⁻¹`, giving the inverse. -/
theorem weil_iso_of_pts {K : Type u} [Field K] (J J' : Over (Spec (CommRingCat.of K)))
    [GrpObj J] [GrpObj J'] [IsAbelianVariety K J] [IsAbelianVariety K J']
    (θ : ∀ {L : Type u} [Field L] (φ : K →+* L), PtsAt J φ ≃* PtsAt J' φ)
    (hθ : ∀ {L L' : Type u} [Field L] [Field L'] (ρ : L →+* L') (φ : K →+* L) (φ' : K →+* L')
      (h : ρ.comp φ = φ') (w : PtsAt J φ),
      θ φ' (PtsAt.map J ρ h w) = PtsAt.map J' ρ h (θ φ w)) :
    ∃ Θ : J ≅ J', IsMonHom Θ.hom ∧
      ∀ {L : Type u} [Field L] (φ : K →+* L) (w : PtsAt J φ), θ φ w = w ≫ Θ.hom :=
  weil_iso_of_pts_aux J J' θ hθ

end W

section N

/-- **(N, EXTERNAL) Néron mapping property for abelian schemes over a Dedekind domain.**  Let `A'`
be a Dedekind domain with fraction field `K`, `𝒥, P` abelian schemes over `A'`.  A homomorphism of
the generic fibres `𝒥_K → P_K` extends to a homomorphism `𝒥 → P`.

References: BLR, *Néron models*, 1.2/8 (an abelian scheme over a Dedekind scheme is the Néron model
of its generic fibre), 7.3/1; Raynaud, *Faisceaux amples*.
Intended proof: the rational map `𝒥 ⇢ P` is defined on the regular scheme `𝒥` (smooth over a
Dedekind scheme) away from codimension `≥ 2`, hence extends to a morphism by Weil's extension
theorem for rational maps into abelian schemes (purity of the branch locus); it is a homomorphism
since `𝒥 ×_{A'} 𝒥` is flat over `A'` so the generic fibre is schematically dense. -/
theorem neron_extend_hom {A' : Type u} [CommRing A'] [IsDedekindDomain A']
    (𝒥 P : Over (Spec (CommRingCat.of A'))) [GrpObj 𝒥] [GrpObj P]
    [IsAbelianScheme 𝒥] [IsAbelianScheme P]
    (f : restrictGrpObj (FractionRing A') 𝒥 ⟶ restrictGrpObj (FractionRing A') P)
    [IsMonHom f] :
    ∃ F : 𝒥 ⟶ P, IsMonHom F ∧ (Over.pullback (specAlg A' (FractionRing A'))).map F = f := by
  obtain ⟨s, hs, E, hE⟩ := exists_partialExt_spread f
  obtain ⟨E', hE'⟩ := exists_partialExt_codim_one s hs E hE
  obtain ⟨F, hF⟩ := exists_extend_of_codim_one E' hE'
  exact ⟨F, isMonHom_of_generic F hF, hF⟩

/-- **(N', EXTERNAL) Uniqueness of the extension**: two morphisms of abelian schemes over a
Dedekind domain with the same generic fibre agree (`𝒥` flat over `A'`, hence `𝒥_K` schematically
dense in `𝒥`, and `P` separated). -/
theorem neron_ext_unique {A' : Type u} [CommRing A'] [IsDedekindDomain A']
    (𝒥 P : Over (Spec (CommRingCat.of A'))) [GrpObj 𝒥] [GrpObj P]
    [IsAbelianScheme 𝒥] [IsAbelianScheme P] (F F' : 𝒥 ⟶ P)
    (h : (Over.pullback (specAlg A' (FractionRing A'))).map F =
      (Over.pullback (specAlg A' (FractionRing A'))).map F') : F = F' := by
  set g := specAlg A' (FractionRing A') with hg
  haveI : IsDomain A' := inferInstance
  haveI : IsReduced (Spec (CommRingCat.of A')) := inferInstance
  haveI : IsDominant g := by
    rw [isDominant_iff, denseRange_iff_closure_range]
    apply Set.eq_univ_of_univ_subset
    have h1 : closure {genericPoint (Spec (CommRingCat.of A'))} = Set.univ :=
      (genericPoint_spec (Spec (CommRingCat.of A'))).def
    rw [← h1]
    exact closure_mono (Set.singleton_subset_iff.2 ⟨_, specAlg_closedPoint⟩)
  haveI : IsSchemeTheoreticallyDominant g := .of_isDominant g
  haveI : QuasiCompact g := inferInstance
  haveI : IsSchemeTheoreticallyDominant (pullback.fst 𝒥.hom g) := inferInstance
  haveI : QuasiCompact (pullback.fst 𝒥.hom g) := inferInstance
  haveI : IsReduced (pullback 𝒥.hom g) := by
    haveI := isAbelianVariety_generic' 𝒥
    haveI : IsIntegral (restrictGrpObj (FractionRing A') 𝒥).left := inferInstance
    exact (inferInstance : IsReduced (restrictGrpObj (FractionRing A') 𝒥).left)
  haveI : IsReduced 𝒥.left :=
    IsSchemeTheoreticallyDominant.isReduced (pullback.fst 𝒥.hom g)
  haveI : IsSeparated P.hom := inferInstance
  have hl := congr_arg (fun m => m.left) h
  refine Over.OverMorphism.ext ?_
  refine ext_of_isDominant_of_isSeparated P.hom (by simp) (pullback.fst 𝒥.hom g) ?_
  have := congr_arg (· ≫ pullback.fst P.hom g) hl
  have e : ∀ G : 𝒥 ⟶ P, ((Over.pullback g).map G).left ≫ pullback.fst P.hom g =
      pullback.fst 𝒥.hom g ≫ G.left := fun G => by
    simp only [Over.pullback, Over.pullback_map_left]
    exact pullback.lift_fst _ _ _
  rwa [e, e] at this

/-- The generic fibre of an abelian scheme over a domain is an abelian variety. -/
theorem isAbelianVariety_generic {A' : Type u} [CommRing A'] [IsDomain A']
    (𝒥 : Over (Spec (CommRingCat.of A'))) [GrpObj 𝒥] [IsAbelianScheme 𝒥] :
    IsAbelianVariety (FractionRing A') (restrictGrpObj (FractionRing A') 𝒥) :=
  isAbelianVariety_generic' 𝒥

end N

end KLOS.Neron.Spec

end
