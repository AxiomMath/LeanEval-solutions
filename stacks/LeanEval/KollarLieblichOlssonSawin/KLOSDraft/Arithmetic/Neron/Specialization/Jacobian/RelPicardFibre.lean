module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.DegreeConstancy
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.RelAJBase
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.CurveAJ
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Weak.Spreading.Restrict
public import StacksFrontier.AlgebraicGeometry.GroupScheme.AbelianSchemeFirstCohomologyGenericPoint

set_option maxSynthPendingDepth 3

/-!
# The fibre of an abelian scheme at a field point is an abelian variety
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  Polynomial Stacks.SheafOfModules KLOS.MordellWeil.Weak.Spreading

universe u

namespace KLOS.Neron.Spec

/-- **The base change of an abelian scheme `P/Spec A` to a field point `Spec κ → Spec A` is an
abelian variety** (fibre at the image point is an abelian variety over the residue field, then
base change along the field extension). -/
theorem isAbelianVariety_restrict {A κ : Type u} [CommRing A] [Field κ] [Algebra A κ]
    (P : Over (Spec (CommRingCat.of A))) [GrpObj P] [IsAbelianScheme P] :
    IsAbelianVariety κ (restrictGrpObj κ P) := by
  set g : Spec (CommRingCat.of κ) ⟶ Spec (CommRingCat.of A) := specAlg A κ with hg
  let y : Spec (CommRingCat.of κ) := IsLocalRing.closedPoint κ
  haveI i : IsIso ((Spec (CommRingCat.of κ)).fromSpecResidueField y) :=
    DegConst.isIso_fromSpecResidueField_of_field y
  let x : Spec (CommRingCat.of A) := g y
  let s : Spec (CommRingCat.of κ) ⟶ Spec ((Spec (CommRingCat.of A)).residueField x) :=
    inv ((Spec (CommRingCat.of κ)).fromSpecResidueField y) ≫ Spec.map (g.residueFieldMap y)
  have hs : s ≫ (Spec (CommRingCat.of A)).fromSpecResidueField x = g := by
    simp only [s, Category.assoc]
    rw [Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField]
    simp
  have hfib := (IsAbelianScheme.fibre_isAbelianVariety (G := P) x)
  have hgi : GeometricallyIntegral (pullback.snd P.hom ((Spec (CommRingCat.of A)).fromSpecResidueField x)) :=
    hfib.toGeometricallyIntegral
  let h₁₁ : pullback P.hom g ⟶ pullback P.hom ((Spec (CommRingCat.of A)).fromSpecResidueField x) :=
    pullback.lift (pullback.fst P.hom g) (pullback.snd P.hom g ≫ s)
      (by rw [pullback.condition, Category.assoc, hs])
  have hw : h₁₁ ≫ pullback.snd P.hom ((Spec (CommRingCat.of A)).fromSpecResidueField x) =
      pullback.snd P.hom g ≫ s := pullback.lift_snd _ _ _
  have hout : IsPullback (h₁₁ ≫ pullback.fst P.hom ((Spec (CommRingCat.of A)).fromSpecResidueField x))
      (pullback.snd P.hom g) P.hom (s ≫ (Spec (CommRingCat.of A)).fromSpecResidueField x) := by
    rw [hs, pullback.lift_fst]
    exact IsPullback.of_hasPullback P.hom g
  have hleft : IsPullback h₁₁ (pullback.snd P.hom g)
      (pullback.snd P.hom ((Spec (CommRingCat.of A)).fromSpecResidueField x)) s :=
    IsPullback.of_right hout hw (IsPullback.of_hasPullback P.hom _)
  have hgi' : GeometricallyIntegral (pullback.snd P.hom g) :=
    MorphismProperty.of_isPullback hleft hgi
  haveI : IsProper (restrictGrpObj κ P).hom := inferInstanceAs (IsProper (pullback.snd P.hom g))
  haveI : GeometricallyIntegral (restrictGrpObj κ P).hom := hgi'
  haveI : IsIntegral (restrictGrpObj κ P).left :=
    GeometricallyIntegral.isIntegral_of_subsingleton (restrictGrpObj κ P).hom
  exact .mk (toIsProperVariety := .mk (toIsVariety := .mk))

section Natural

variable {k : Type u} [Field k] {U T : Scheme.{u}} {p : U ⟶ Spec (CommRingCat.of k)} {f : k[X]}
  {c : Chart p f} {π : T ⟶ U} {J : Over (Spec (CommRingCat.of (Localization.Away f)))} [GrpObj J]
  [IsDomain (Localization.Away f)]

/-- Naturality of the Abel–Jacobi maps of a `ModelAJ` along field extensions `ρ : L → L'`
(`ψ' = ρ ∘ ψ`; pullback of classes along `T_{ψ'} → T_ψ` is compatible with `aj`). -/
def ModelAJ.Natural (M : ModelAJ c π J) : Prop :=
  ∀ {L L' : Type u} [Field L] [Field L'] (ψ : Localization.Away f →+* L) (hψ : EssFT ψ)
    (ρ : L →+* L') (ψ' : Localization.Away f →+* L') (hψ' : EssFT ψ') (h : ρ.comp ψ = ψ')
    (x : picDegZero (baseFibreπ c π ψ)) (x' : picDegZero (baseFibreπ c π ψ')),
    pullbackPicardHom (baseFibreMap c π ρ h) (x : (baseFibre c π ψ).picardGroup) =
      (x' : (baseFibre c π ψ').picardGroup) →
      M.aj ψ' hψ' (Multiplicative.ofAdd x') = PtsAt.map J ρ h (M.aj ψ hψ (Multiplicative.ofAdd x))

end Natural

section FibreCurveAJ

variable {k : Type u} [Field k] {U T : Scheme.{u}} {p : U ⟶ Spec (CommRingCat.of k)} {f : k[X]}
  {c : Chart p f} {π : T ⟶ U} [IsDomain (Localization.Away f)]
  {P : Over (Spec (CommRingCat.of (Localization.Away f)))} [GrpObj P]
  {κ : Type u} [Field κ] (κ₀ : Localization.Away f →+* κ)

/-- Points of the fibre `P_κ = P ×_{A'} κ`: `P_κ(φ) = P(φ ∘ κ₀)`. -/
def fibrePts (P : Over (Spec (CommRingCat.of (Localization.Away f)))) [GrpObj P]
    {L : Type u} [Field L] (φ : κ →+* L) :
    letI : Algebra (Localization.Away f) κ := κ₀.toAlgebra
    PtsAt (restrictGrpObj κ P) φ ≃* PtsAt P (φ.comp κ₀) :=
  letI : Algebra (Localization.Away f) κ := κ₀.toAlgebra
  restrictPts P φ

theorem fibrePts_map (P : Over (Spec (CommRingCat.of (Localization.Away f)))) [GrpObj P]
    {L L' : Type u} [Field L] [Field L'] (ρ : L →+* L') (φ : κ →+* L) (φ' : κ →+* L')
    (h : ρ.comp φ = φ') :
    letI : Algebra (Localization.Away f) κ := κ₀.toAlgebra
    ∀ w : PtsAt (restrictGrpObj κ P) φ,
      fibrePts κ₀ P φ' (PtsAt.map (restrictGrpObj κ P) ρ h w) =
        PtsAt.map P ρ (comp_assoc_aux κ₀ ρ φ φ' h) (fibrePts κ₀ P φ w) := by
  letI : Algebra (Localization.Away f) κ := κ₀.toAlgebra
  intro w
  exact restrictPts_map P ρ h w

theorem pic_cancel_aux {E E' B B' : Scheme.{u}} (e' : E' ≅ B') (e : E ⟶ B) (m : B' ⟶ B)
    (n : E' ⟶ E) (hn : n ≫ e = e'.hom ≫ m) (y : B.picardGroup) (y' : B'.picardGroup)
    (hx : pullbackPicardHom n (pullbackPicardHom e y) = pullbackPicardHom e'.hom y') :
    pullbackPicardHom m y = y' := by
  have key : pullbackPicardHom e'.hom (pullbackPicardHom m y) = pullbackPicardHom e'.hom y' := by
    rw [← hx, ← pullbackPicardHom_comp_apply, ← pullbackPicardHom_comp_apply, hn]
  have := congrArg (pullbackPicardHom e'.inv) key
  rwa [pullbackPicardHom_inv_pullbackPicardHom, pullbackPicardHom_inv_pullbackPicardHom] at this

/-- Converse of `fibreAJEquiv_natural`: if the transported classes on `(T_κ)_{L'} → (T_κ)_L`
correspond, so do the classes on `T_{φ'κ} → T_{φκ}`. -/
theorem fibreAJEquiv_natural_conv {L L' : Type u} [Field L] [Field L']
    (φ : κ →+* L) (ρ : L →+* L') (φ' : κ →+* L') (h : ρ.comp φ = φ')
    (y : picDegZero (baseFibreπ c π (φ.comp κ₀))) (y' : picDegZero (baseFibreπ c π (φ'.comp κ₀)))
    (hx : pullbackPicardHom (extNatMap c π κ₀ φ ρ φ' h)
      ((Multiplicative.toAdd (fibreAJEquiv c π κ₀ φ (Multiplicative.ofAdd y)) : picDegZero _) :
        (extCurve (baseFibreπ c π κ₀) φ).picardGroup) =
      ((Multiplicative.toAdd (fibreAJEquiv c π κ₀ φ' (Multiplicative.ofAdd y')) : picDegZero _) :
        (extCurve (baseFibreπ c π κ₀) φ').picardGroup)) :
    pullbackPicardHom (baseFibreMap c π ρ
      (by rw [← h]; rfl : ρ.comp (φ.comp κ₀) = φ'.comp κ₀))
      (y : (baseFibre c π (φ.comp κ₀)).picardGroup) =
      (y' : (baseFibre c π (φ'.comp κ₀)).picardGroup) := by
  rw [fibreAJEquiv_val, fibreAJEquiv_val] at hx
  exact pic_cancel_aux (fibreExtIso c π κ₀ φ') (fibreExtIso c π κ₀ φ).hom _
    (extNatMap c π κ₀ φ ρ φ' h) (extNatMap_comp_iso c π κ₀ φ ρ φ' h) _ _ hx

theorem comp_eq_id_aux {C : Type*} [Category C] {E B Z : C} (b : E ⟶ B) (t : B ⟶ Z) (e : E ⟶ Z)
    (hb : b ≫ t = e) (σ : Z ⟶ E) (h : σ ≫ e = 𝟙 Z) : (σ ≫ b) ≫ t = 𝟙 Z := by
  rw [Category.assoc, hb, h]

/-- The Abel–Jacobi map of the fibre `P_κ`, induced by `M`. -/
def fibreAj (M : ModelAJ c π P) (hκ : EssFT κ₀) {L : Type u} [Field L] (φ : κ →+* L) (hφ : EssFT φ) :
    letI : Algebra (Localization.Away f) κ := κ₀.toAlgebra
    Multiplicative (picDegZero (extCurveπ (baseFibreπ c π κ₀) φ)) →*
      PtsAt (restrictGrpObj κ P) φ :=
  letI : Algebra (Localization.Away f) κ := κ₀.toAlgebra
  ((fibrePts κ₀ P φ).symm.toMonoidHom).comp
    ((M.aj (φ.comp κ₀) (essFT_comp κ₀ φ hκ hφ)).comp (fibreAJEquiv c π κ₀ φ).symm.toMonoidHom)

theorem fibreAj_injective (M : ModelAJ c π P) (hκ : EssFT κ₀) {L : Type u} [Field L]
    (φ : κ →+* L) (hφ : EssFT φ) : Function.Injective (fibreAj κ₀ M hκ φ hφ) :=
  (fibrePts κ₀ P φ).symm.injective.comp ((M.aj_injective _ _).comp
    (fibreAJEquiv c π κ₀ φ).symm.injective)

theorem fibreAj_surjective (M : ModelAJ c π P) (hκ : EssFT κ₀) {L : Type u} [Field L]
    (φ : κ →+* L) (hφ : EssFT φ)
    (hp : ∃ σ : Spec (CommRingCat.of L) ⟶ extCurve (baseFibreπ c π κ₀) φ,
      σ ≫ extCurveπ (baseFibreπ c π κ₀) φ = 𝟙 _) :
    Function.Surjective (fibreAj κ₀ M hκ φ hφ) := by
  obtain ⟨σ, hσ⟩ := hp
  have hσ' : ∃ σ' : Spec (CommRingCat.of L) ⟶ baseFibre c π (φ.comp κ₀),
      σ' ≫ baseFibreπ c π (φ.comp κ₀) = 𝟙 _ := by
    exact ⟨σ ≫ (fibreExtIso c π κ₀ φ).hom,
      comp_eq_id_aux _ _ _ (fibreExtIso_hom_comp c π κ₀ φ) σ hσ⟩
  exact (fibrePts κ₀ P φ).symm.surjective.comp ((M.aj_surjective _ _ hσ').comp
    (fibreAJEquiv c π κ₀ φ).symm.surjective)

private theorem fibreAj_natural_hyy {L L' : Type u} [Field L] [Field L']
    (φ : κ →+* L) (ρ : L →+* L') (φ' : κ →+* L') (h : ρ.comp φ = φ')
    (x : picDegZero (extCurveπ (baseFibreπ c π κ₀) φ))
    (x' : picDegZero (extCurveπ (baseFibreπ c π κ₀) φ'))
    (y : picDegZero (baseFibreπ c π (φ.comp κ₀))) (y' : picDegZero (baseFibreπ c π (φ'.comp κ₀)))
    (e1 : fibreAJEquiv c π κ₀ φ (Multiplicative.ofAdd y) = Multiplicative.ofAdd x)
    (e2 : fibreAJEquiv c π κ₀ φ' (Multiplicative.ofAdd y') = Multiplicative.ofAdd x')
    (hxx' : pullbackPicardHom (extNatMap c π κ₀ φ ρ φ' h)
      (x : (extCurve (baseFibreπ c π κ₀) φ).picardGroup) =
      (x' : (extCurve (baseFibreπ c π κ₀) φ').picardGroup)) :
    pullbackPicardHom (baseFibreMap c π ρ
      (by rw [← h]; rfl : ρ.comp (φ.comp κ₀) = φ'.comp κ₀))
      (y : (baseFibre c π (φ.comp κ₀)).picardGroup) =
      (y' : (baseFibre c π (φ'.comp κ₀)).picardGroup) := by
  refine fibreAJEquiv_natural_conv κ₀ φ ρ φ' h y y' ?_
  rw [e1, e2]
  exact hxx'

theorem fibreAj_natural (M : ModelAJ c π P) (hM : M.Natural) (hκ : EssFT κ₀) {L L' : Type u}
    [Field L] [Field L'] (φ : κ →+* L) (hφ : EssFT φ) (ρ : L →+* L') (φ' : κ →+* L')
    (hφ' : EssFT φ') (h : ρ.comp φ = φ')
    (x : picDegZero (extCurveπ (baseFibreπ c π κ₀) φ))
    (x' : picDegZero (extCurveπ (baseFibreπ c π κ₀) φ'))
    (hxx' : pullbackPicardHom (extNatMap c π κ₀ φ ρ φ' h)
      (x : (extCurve (baseFibreπ c π κ₀) φ).picardGroup) =
      (x' : (extCurve (baseFibreπ c π κ₀) φ').picardGroup)) :
    letI : Algebra (Localization.Away f) κ := κ₀.toAlgebra
    fibreAj κ₀ M hκ φ' hφ' (Multiplicative.ofAdd x') =
      PtsAt.map (restrictGrpObj κ P) ρ h (fibreAj κ₀ M hκ φ hφ (Multiplicative.ofAdd x)) := by
  letI : Algebra (Localization.Away f) κ := κ₀.toAlgebra
  obtain ⟨y, hy⟩ : ∃ y : picDegZero (baseFibreπ c π (φ.comp κ₀)), y =
    Multiplicative.toAdd ((fibreAJEquiv c π κ₀ φ).symm (Multiplicative.ofAdd x)) := ⟨_, rfl⟩
  obtain ⟨y', hy'⟩ : ∃ y' : picDegZero (baseFibreπ c π (φ'.comp κ₀)), y' =
    Multiplicative.toAdd ((fibreAJEquiv c π κ₀ φ').symm (Multiplicative.ofAdd x')) := ⟨_, rfl⟩
  have e1 : fibreAJEquiv c π κ₀ φ (Multiplicative.ofAdd y) = Multiplicative.ofAdd x := by
    rw [hy, ofAdd_toAdd]; exact MulEquiv.apply_symm_apply _ _
  have e2 : fibreAJEquiv c π κ₀ φ' (Multiplicative.ofAdd y') = Multiplicative.ofAdd x' := by
    rw [hy', ofAdd_toAdd]; exact MulEquiv.apply_symm_apply _ _
  have hyy := fibreAj_natural_hyy κ₀ φ ρ φ' h x x' y y' e1 e2 hxx'
  have hnat := hM (φ.comp κ₀) (essFT_comp κ₀ φ hκ hφ) ρ (φ'.comp κ₀)
    (essFT_comp κ₀ φ' hκ hφ') (comp_assoc_aux κ₀ ρ φ φ' h) y y' hyy
  have e3 : (fibreAJEquiv c π κ₀ φ').symm (Multiplicative.ofAdd x') = Multiplicative.ofAdd y' := by
    rw [hy']; rfl
  have e4 : (fibreAJEquiv c π κ₀ φ).symm (Multiplicative.ofAdd x) = Multiplicative.ofAdd y := by
    rw [hy]; rfl
  simp only [fibreAj, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, e3, e4]
  rw [MulEquiv.symm_apply_eq, fibrePts_map, MulEquiv.apply_symm_apply]
  exact hnat

/-- **The fibre `P_κ` of an abelian scheme with natural Abel–Jacobi maps is a `CurveAJ` of the fibre
curve `T_{κ₀}`.** -/
def fibreCurveAJ [IsCommMonObj P] [IsAbelianScheme P]
    (M : ModelAJ c π P) (hM : M.Natural) (hκ : EssFT κ₀) : CurveAJ (baseFibreπ c π κ₀) :=
  letI : Algebra (Localization.Away f) κ := κ₀.toAlgebra
  letI : IsAbelianVariety κ (restrictGrpObj κ P) := isAbelianVariety_restrict P
  letI : IsCommMonObj (restrictGrpObj κ P) :=
    isCommMonObj_of_isProper_of_geometricallyIntegral (restrictGrpObj κ P)
  { J := restrictGrpObj κ P
    aj := fun {L} _ φ hφ => fibreAj κ₀ M hκ φ hφ
    aj_injective := fun {L} _ φ hφ => fibreAj_injective κ₀ M hκ φ hφ
    aj_surjective := fun {L} _ φ hφ hp => fibreAj_surjective κ₀ M hκ φ hφ hp
    aj_natural := fun {L L'} _ _ φ hφ ρ φ' hφ' h g hgπ hgι x x' hxx' => by
      have hg : g = extNatMap c π κ₀ φ ρ φ' h :=
        pullback.hom_ext (hgι.trans (extNatMap_ι c π κ₀ φ ρ φ' h).symm)
          (hgπ.trans (extNatMap_π c π κ₀ φ ρ φ' h).symm)
      subst hg
      exact fibreAj_natural κ₀ M hM hκ φ hφ ρ φ' hφ' h x x' hxx' }

end FibreCurveAJ

end KLOS.Neron.Spec

end
