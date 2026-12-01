module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.RelPicL3cJac
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.RelPicL3cFam
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.RelPicL3cG21
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.RelPicL3cCurve
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.RelPicL3cG22
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.RelPicL3cG24
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.RelPicL3cG23

set_option maxSynthPendingDepth 3

/-!
# Decomposition of G2 `exists_classifyingData`

`ClassifyingData` (moved here from `RelPicL3cG`) and the proof of
`exists_classifyingData_of_leaves` from the sub-leaves (each proved elsewhere in this directory)

* (G2.1) `exists_jacobian_univ` : universal property of the Jacobian of a pointed curve over `M`
  (scheme-level: every family of degree-zero line bundles over an `M`-scheme `S` is classified by a
  morphism `S ⟶ J`, compatible with `aj` on `M`-points);
* (G2.2) `exists_univ_family` : the Poincaré bundle `PB` pulled back along `β` is a family of line
  bundles `N` on `T_ψ ×_M 𝒥_ψ` restricting to `cls` on `M`-points;
* (G2.3) `univ_family_degree_zero` : `N` has degree `0` at every field point of `𝒥_ψ`;
* (G2.4) `isMonHom_of_pts_mul` : a morphism of abelian varieties over `M = M̄` multiplicative on
  `M`-points is a homomorphism.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Polynomial Stacks.SheafOfModules

universe u

namespace KLOS.Neron.Spec.R2

variable {k : Type u} [Field k] {U T : Scheme.{u}} {j : U ⟶ P1 k} {π : T ⟶ U}

/-- The morphism-level data for the fibre at `ψ : A' → M`: an abelian variety `𝒥'` over `M` with
`𝒥'(M) = 𝒥(ψ)`, the Jacobian `J` of the fibre `T_ψ` (Abel–Jacobi `aj` bijective on `M`-points), and a
homomorphism `φ : 𝒥' ⟶ J` realising a given classifying map `cl : 𝒥(ψ) → Pic(T_ψ)` on points
whenever `cl` lands in degree `0`. -/
structure ClassifyingData {f' : k[X]} {p : U ⟶ Spec (CommRingCat.of k)} (c' : Chart p f') (π : T ⟶ U)
    (𝒥 : Over (Spec (CommRingCat.of (Localization.Away f')))) [GrpObj 𝒥]
    {M : Type u} [Field M] (ψ : Localization.Away f' →+* M)
    (cl : PtsAt 𝒥 ψ → (baseFibre c' π ψ).picardGroup) where
  𝒥' : Over (Spec (CommRingCat.of M))
  [grp : GrpObj 𝒥']
  [comm : IsCommMonObj 𝒥']
  [abelian : IsAbelianVariety M 𝒥']
  e : PtsAt 𝒥' (RingHom.id M) ≃* PtsAt 𝒥 ψ
  J : Over (Spec (CommRingCat.of M))
  [grpJ : GrpObj J]
  [commJ : IsCommMonObj J]
  [abelianJ : IsAbelianVariety M J]
  aj : Multiplicative (picDegZero (baseFibreπ c' π ψ)) →* PtsAt J (RingHom.id M)
  aj_bijective : Function.Bijective aj
  φ : 𝒥' ⟶ J
  [monHom : IsMonHom φ]
  φ_spec : ∀ (b : PtsAt 𝒥' (RingHom.id M)) (h : cl (e b) ∈ picDegZero (baseFibreπ c' π ψ)),
    b ≫ φ = aj (Multiplicative.ofAdd ⟨cl (e b), h⟩)

attribute [instance] ClassifyingData.grp ClassifyingData.comm ClassifyingData.abelian
  ClassifyingData.grpJ ClassifyingData.commJ ClassifyingData.abelianJ ClassifyingData.monHom

/-! ### (G2.1) Universal property of the Jacobian of a pointed curve -/

/-- **(G2.1) The Jacobian of a pointed curve over `M` represents families of degree-zero line
bundles.**  For a smooth projective geometrically connected curve `s : X → Spec M` with an
`M`-point `σ`, there are an abelian variety `J` over `M` and a bijective Abel–Jacobi homomorphism
`aj : Pic⁰(X) → J(M)` such that for every `M`-scheme `S` and every line bundle class `N` on
`X ×_M S` which has degree `0` on every fibre `X_L → Spec L` over every field point `x : Spec L → S`,
there is a morphism `χ : S ⟶ J` of `M`-schemes with `b ≫ χ = aj (N|_{X × b})` for every `M`-point
`b` of `S`.  (`S` is of finite type over `M`: such `S` lie in a big fppf site containing `X` and
`Spec M`, `BigFppfSite.contains_of_locallyOfFiniteType`; a site cannot contain all `S`.)

Proof sketch: `J := Stacks.PicardFunctor.jacobianGrp B hX hk fb σ hσ` for a big fppf site `B`
containing `X`, `Spec M`, `S` and (PIC-1 / `Pless.Main`) `picardFunctor` representable;
`aj := Pointed.ajHom` (`exists_curveAJ_of_point`, transport along `extCurve s id ≅ X`); `N` gives
`toPicardFunctorHom B … S N`, in `degreeZeroAddSubgroup` by hypothesis, whence
`χ` by `jacobianHomAddEquiv`; compatibility on `M`-points is `ptsEquiv_natural`/`ajEquiv_natural`
(Yoneda). -/
theorem exists_jacobian_univ {M : Type u} [Field M] [IsAlgClosed M] {X : Scheme.{u}}
    (s : X ⟶ Spec (CommRingCat.of M)) (h1 : SmoothOfRelativeDimension 1 s)
    (h2 : IsProjectiveMorphism s) (h3 : KLOS.Neron.GeomConnectedFibres s)
    (σ : Spec (CommRingCat.of M) ⟶ X) (hσ : σ ≫ s = 𝟙 _) :
    ∃ (J : Over (Spec (CommRingCat.of M))) (_ : GrpObj J) (_ : IsCommMonObj J)
      (_ : IsAbelianVariety M J)
      (aj : Multiplicative (picDegZero s) →* PtsAt J (RingHom.id M)), Function.Bijective aj ∧
      ∀ (S : Over (Spec (CommRingCat.of M))) [LocallyOfFiniteType S.hom] [QuasiCompact S.hom]
        (N : (famScheme s S).picardGroup),
        (∀ (L : Type u) [Field L] (x : Spec (CommRingCat.of L) ⟶ S.left),
          pullbackPicardHom (famPull s S x) N ∈ picDegZero (pullback.snd s (x ≫ S.hom))) →
        ∃ χ : S ⟶ J, ∀ (b : (Over.mk (Spec.map (CommRingCat.ofHom (RingHom.id M))) :
              Over (Spec (CommRingCat.of M))) ⟶ S)
            (hb : pullbackPicardHom (ptPull s S b) N ∈ picDegZero s),
          b ≫ χ = aj (Multiplicative.ofAdd ⟨pullbackPicardHom (ptPull s S b) N, hb⟩) :=
  G21.exists_jacobian_univ_proof s h1 h2 h3 σ hσ

/-! ### The fibre `𝒥_ψ`, the universal family, and the point of `T_ψ` -/

section Fibre

variable {f' : k[X]} {c' : Chart (j ≫ P1.toSpec k) f'}
    {𝒥 : Over (Spec (CommRingCat.of (Localization.Away f')))} [GrpObj 𝒥] [IsCommMonObj 𝒥]
    [IsAbelianScheme 𝒥]

/-- `𝒥_ψ(M) ≅ 𝒥(ψ)`. -/
def fibrePtsEquiv {M : Type u} [Field M] (ψ : Localization.Away f' →+* M) :
    PtsAt (fibreAV 𝒥 ψ) (RingHom.id M) ≃* PtsAt 𝒥 ψ :=
  letI : Algebra (Localization.Away f') M := ψ.toAlgebra
  KLOS.MordellWeil.Weak.Spreading.restrictPts' 𝒥 (RingHom.id M) ψ rfl

/-- The `M`-point of `T_ψ` induced by the section of the cover `B`. -/
def coverPt (P : PoincareData c' π 𝒥) {M : Type u} [Field M] (β : P.cov.B →+* M) :
    Spec (CommRingCat.of M) ⟶
      baseFibre c' π (β.comp (algebraMap (Localization.Away f') P.cov.B)) :=
  pullback.lift (Spec.map (CommRingCat.ofHom β) ≫ P.cov.σ) (𝟙 _) (by
    rw [Category.assoc, P.cov.hσ, Category.id_comp, ← Spec.map_comp_assoc]
    rfl)

theorem coverPt_π (P : PoincareData c' π 𝒥) {M : Type u} [Field M] (β : P.cov.B →+* M) :
    coverPt P β ≫ baseFibreπ c' π (β.comp (algebraMap (Localization.Away f') P.cov.B)) = 𝟙 _ :=
  pullback.lift_snd _ _ _

/-- **(G2.2) The universal family.**  The Poincaré bundle pulled back along `β` is a line bundle
class `N` on `T_ψ ×_M 𝒥_ψ` whose restriction along each `M`-point `b` of `𝒥_ψ` is `cls β (b)`.
Proof sketch: the map `univ : T_ψ ×_M 𝒥_ψ ⟶ T_B ×_B 𝒥_B` (`pullback.lift` of `clsAux β ∘ fst` and
`𝒥_ψ ⟶ 𝒥_B` over `Spec β`), `N := univ^*PB`; for a point `b`,
`clsMap β (e b) = ptPull b ≫ univ` (`pullback.hom_ext`). -/
theorem exists_univ_family (P : PoincareData c' π 𝒥) {M : Type u} [Field M]
    (β : P.cov.B →+* M) :
    ∃ N : (famScheme (baseFibreπ c' π (β.comp (algebraMap (Localization.Away f') P.cov.B)))
        (fibreAV 𝒥 (β.comp (algebraMap (Localization.Away f') P.cov.B)))).picardGroup,
      ∀ b : PtsAt (fibreAV 𝒥 (β.comp (algebraMap (Localization.Away f') P.cov.B))) (RingHom.id M),
        cls c' π 𝒥 P.PB β (fibrePtsEquiv (𝒥 := 𝒥) (β.comp (algebraMap (Localization.Away f') P.cov.B)) b) =
          pullbackPicardHom (ptPull (baseFibreπ c' π
            (β.comp (algebraMap (Localization.Away f') P.cov.B)))
              (fibreAV 𝒥 (β.comp (algebraMap (Localization.Away f') P.cov.B))) b) N := by
  refine ⟨pullbackPicardHom (univMap P β) P.PB, fun b => ?_⟩
  letI : Algebra (Localization.Away f') M :=
    (β.comp (algebraMap (Localization.Away f') P.cov.B)).toAlgebra
  have hc : (fibrePtsEquiv (𝒥 := 𝒥) (β.comp (algebraMap (Localization.Away f') P.cov.B)) b).left =
      b.left ≫ pullback.fst _ _ :=
    KLOS.MordellWeil.Weak.Spreading.restrictPts_left (R₂ := M) 𝒥 (ψ := RingHom.id M) b
  rw [← pullbackPicardHom_comp_apply]
  unfold cls
  have hid := Over.w b
  simp only [Over.mk_hom, spec_id_eq'] at hid
  rw [clsMap_eq P β b _ hc (ptPull (baseFibreπ c' π
        (β.comp (algebraMap (Localization.Away f') P.cov.B)))
          (fibreAV 𝒥 (β.comp (algebraMap (Localization.Away f') P.cov.B))) b)
    (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)]

/-- **(G2.3) The universal family has degree `0` at every field point of `𝒥_ψ`.**  Proof sketch:
`X_F = T_ψ ×_M 𝒥_ψ → 𝒥_ψ` is proper, flat, of finite presentation (base change of the smooth
projective curve), so the degree of `N` on the fibres, `x ↦ χ(N_x) - χ(𝒪_x)`, is locally constant
(`isLocallyConstant_fibreχ_sub`, `ofSchemeDegree_pullback_eq`), hence constant on the connected
(irreducible, `IsAbelianVariety`) `𝒥_ψ`; at the `M`-points it is `0` by hypothesis `hdeg`. -/
theorem univ_family_degree_zero (h : Setting k U T j π) (P : PoincareData c' π 𝒥)
    {M : Type u} [Field M] (β : P.cov.B →+* M)
    (N : (famScheme (baseFibreπ c' π (β.comp (algebraMap (Localization.Away f') P.cov.B)))
        (fibreAV 𝒥 (β.comp (algebraMap (Localization.Away f') P.cov.B)))).picardGroup)
    (hN : ∀ b : PtsAt (fibreAV 𝒥 (β.comp (algebraMap (Localization.Away f') P.cov.B))) (RingHom.id M),
      cls c' π 𝒥 P.PB β (fibrePtsEquiv (𝒥 := 𝒥) (β.comp (algebraMap (Localization.Away f') P.cov.B)) b) =
        pullbackPicardHom (ptPull (baseFibreπ c' π
          (β.comp (algebraMap (Localization.Away f') P.cov.B)))
            (fibreAV 𝒥 (β.comp (algebraMap (Localization.Away f') P.cov.B))) b) N)
    (hdeg : ∀ b, cls c' π 𝒥 P.PB β b ∈ picDegZero (baseFibreπ c' π
      (β.comp (algebraMap (Localization.Away f') P.cov.B)))) :
    ∀ (L : Type u) [Field L] (x : Spec (CommRingCat.of L) ⟶
        (fibreAV 𝒥 (β.comp (algebraMap (Localization.Away f') P.cov.B))).left),
      pullbackPicardHom (famPull (baseFibreπ c' π
        (β.comp (algebraMap (Localization.Away f') P.cov.B)))
          (fibreAV 𝒥 (β.comp (algebraMap (Localization.Away f') P.cov.B))) x) N ∈
        picDegZero (pullback.snd (baseFibreπ c' π
          (β.comp (algebraMap (Localization.Away f') P.cov.B)))
          (x ≫ (fibreAV 𝒥 (β.comp (algebraMap (Localization.Away f') P.cov.B))).hom)) := by
  intro L _ x
  have hyps := Curve.baseChange_hyps_general π
    (Spec.map (CommRingCat.ofHom (β.comp (algebraMap (Localization.Away f') P.cov.B)))
      ≫ c'.ι) h.smooth h.projective h.connected
  have hy1 := hyps.1
  have hy2 := hyps.2.1
  haveI : SmoothOfRelativeDimension 1
      (baseFibreπ c' π (β.comp (algebraMap (Localization.Away f') P.cov.B))) := hy1
  haveI : IsProper (baseFibreπ c' π (β.comp (algebraMap (Localization.Away f') P.cov.B))) :=
    isProper_of_isProjectiveMorphism _ hy2
  haveI : PreconnectedSpace
      (fibreAV 𝒥 (β.comp (algebraMap (Localization.Away f') P.cov.B))).left := by
    haveI : IsIntegral (fibreAV 𝒥 (β.comp (algebraMap (Localization.Away f') P.cov.B))).left :=
      inferInstance
    infer_instance
  let b : PtsAt (fibreAV 𝒥 (β.comp (algebraMap (Localization.Away f') P.cov.B))) (RingHom.id M) := 1
  have hb : b.left ≫ (fibreAV 𝒥 (β.comp (algebraMap (Localization.Away f') P.cov.B))).hom
      = 𝟙 _ := by
    have hb := Over.w b
    simp only [Over.mk_hom, spec_id_eq'] at hb
    exact hb
  have h0 := hdeg (fibrePtsEquiv (𝒥 := 𝒥) (β.comp (algebraMap (Localization.Away f') P.cov.B)) b)
  rw [hN b] at h0
  exact G23.degree_zero_of_section _ _ N b.left hb h0 L x

end Fibre

/-- **(G2.4) A morphism of abelian varieties over `M = M̄` which is multiplicative on `M`-points is
a homomorphism.**  Proof sketch: `χ ∘ m` and `m ∘ (χ × χ) : A × A ⟶ B` agree on `M`-points of the
reduced finite type `M̄`-scheme `A × A`, and `B` is separated, so they agree
(`ext_of_apply_closedPoint_eq_of_comp_eq`-type lemma, Nullstellensatz). -/
theorem isMonHom_of_pts_mul {M : Type u} [Field M] [IsAlgClosed M]
    {A B : Over (Spec (CommRingCat.of M))} [GrpObj A] [GrpObj B] [IsAbelianVariety M A]
    [IsAbelianVariety M B] (χ : A ⟶ B)
    (hmul : ∀ a a' : PtsAt A (RingHom.id M), (a * a') ≫ χ = (a ≫ χ) * (a' ≫ χ)) :
    IsMonHom χ := by
  haveI : IsCommMonObj A := isCommMonObj_of_isProper_of_geometricallyIntegral A
  haveI : IsCommMonObj B := isCommMonObj_of_isProper_of_geometricallyIntegral B
  exact KLOS.AV.isMonHom_of_unit_comp χ (unit_comp_of_pts_mul χ hmul)

/-! ### Assembly -/

section Assembly

variable {f' : k[X]} {c' : Chart (j ≫ P1.toSpec k) f'}
    {𝒥 : Over (Spec (CommRingCat.of (Localization.Away f')))} [GrpObj 𝒥] [IsCommMonObj 𝒥]
    [IsAbelianScheme 𝒥]

/-- **G2 from the leaves G2.1–G2.4** (and the conclusion `H1` of G1: degree `0` and additivity of
`cls_β` over algebraically closed `M`). -/
theorem exists_classifyingData_of_leaves (h : Setting k U T j π) (P : PoincareData c' π 𝒥)
    (s1 : Localization.Away f') (hs1 : s1 ≠ 0)
    (H1 : ∀ {M : Type u} [Field M] [IsAlgClosed M] (β : P.cov.B →+* M),
        β (algebraMap (Localization.Away f') P.cov.B s1) ≠ 0 →
        (∀ b, cls c' π 𝒥 P.PB β b ∈
          picDegZero (baseFibreπ c' π (β.comp (algebraMap (Localization.Away f') P.cov.B)))) ∧
        (∀ b b', cls c' π 𝒥 P.PB β (b * b') = cls c' π 𝒥 P.PB β b + cls c' π 𝒥 P.PB β b') ∧
        Function.Injective (cls c' π 𝒥 P.PB β)) :
    ∃ s : Localization.Away f', s ≠ 0 ∧
      ∀ {M : Type u} [Field M] [IsAlgClosed M] (β : P.cov.B →+* M),
        β (algebraMap (Localization.Away f') P.cov.B s) ≠ 0 →
        Nonempty (ClassifyingData c' π 𝒥
          (β.comp (algebraMap (Localization.Away f') P.cov.B)) (cls c' π 𝒥 P.PB β)) := by
  refine ⟨s1, hs1, fun {M} _ _ β hβ => ?_⟩
  obtain ⟨hdeg, hadd, -⟩ := H1 β hβ
  let ψ := β.comp (algebraMap (Localization.Away f') P.cov.B)
  obtain ⟨hy1, hy2, hy3⟩ := Curve.baseChange_hyps_general π (Spec.map (CommRingCat.ofHom ψ) ≫ c'.ι)
    h.smooth h.projective h.connected
  obtain ⟨J, gJ, cJ, aJ, aj, hajb, hU⟩ := exists_jacobian_univ (baseFibreπ c' π ψ) hy1 hy2 hy3
    (coverPt P β) (coverPt_π P β)
  obtain ⟨N, hN⟩ := exists_univ_family P β
  have hN0 := univ_family_degree_zero h P β N hN hdeg
  obtain ⟨χ, hχ⟩ := hU (fibreAV 𝒥 ψ) N hN0
  haveI : IsCommMonObj (fibreAV 𝒥 ψ) :=
    isCommMonObj_of_isProper_of_geometricallyIntegral (fibreAV 𝒥 ψ)
  have hb : ∀ b : PtsAt (fibreAV 𝒥 ψ) (RingHom.id M),
      pullbackPicardHom (ptPull (baseFibreπ c' π ψ) (fibreAV 𝒥 ψ) b) N ∈
        picDegZero (baseFibreπ c' π ψ) := fun b => by
    rw [← hN b]; exact hdeg _
  have hmul : ∀ a a' : PtsAt (fibreAV 𝒥 ψ) (RingHom.id M),
      (a * a') ≫ χ = (a ≫ χ) * (a' ≫ χ) := by
    intro a a'
    have hsum : pullbackPicardHom (ptPull (baseFibreπ c' π ψ) (fibreAV 𝒥 ψ) (a * a')) N =
        pullbackPicardHom (ptPull (baseFibreπ c' π ψ) (fibreAV 𝒥 ψ) a) N +
          pullbackPicardHom (ptPull (baseFibreπ c' π ψ) (fibreAV 𝒥 ψ) a') N :=
      (hN (a * a')).symm.trans ((congrArg (cls c' π 𝒥 P.PB β) (map_mul _ a a')).trans
        ((hadd _ _).trans (congrArg₂ (· + ·) (hN a) (hN a'))))
    calc (a * a') ≫ χ = aj (Multiplicative.ofAdd ⟨_, hb (a * a')⟩) := hχ _ _
      _ = aj (Multiplicative.ofAdd ⟨_, hb a⟩ * Multiplicative.ofAdd ⟨_, hb a'⟩) :=
          congrArg aj (congrArg Multiplicative.ofAdd (Subtype.ext hsum))
      _ = aj (Multiplicative.ofAdd ⟨_, hb a⟩) * aj (Multiplicative.ofAdd ⟨_, hb a'⟩) :=
          map_mul _ _ _
      _ = (a ≫ χ) * (a' ≫ χ) := by rw [← hχ a (hb a), ← hχ a' (hb a')]
  haveI := isMonHom_of_pts_mul χ hmul
  exact ⟨{ 𝒥' := fibreAV 𝒥 ψ
           e := fibrePtsEquiv ψ
           J := J
           aj := aj
           aj_bijective := hajb
           φ := χ
           φ_spec := fun b hb' =>
             (hχ b (hb b)).trans (congrArg aj (congrArg Multiplicative.ofAdd
               (Subtype.ext (hN b).symm))) }⟩

end Assembly

end KLOS.Neron.Spec.R2

end
