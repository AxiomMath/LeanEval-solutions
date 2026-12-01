module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.RelPicR2_L2Gen
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.WeilIso
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.GenericAV
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.RelPicR2_L2BC

set_option maxSynthPendingDepth 3

/-!
# L2 (generic Poincaré bundle): Weil isomorphism of the generic fibre and base-change bridge
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  Polynomial Stacks.SheafOfModules
open scoped CategoryTheory.MonObj

universe u

namespace KLOS.Neron.Spec.R2.L2.Gen

open KLOS.MordellWeil.Weak.Spreading (restrictGrpObj restrictPts restrictPts' specAlg restrictPts_left restrictPts_map)

section Weil

variable {k : Type u} [Field k] {U T : Scheme.{u}} {p : U ⟶ Spec (CommRingCat.of k)} {f f' : k[X]}
  [IsDomain (Localization.Away f)] [IsDomain (Localization.Away f')]
  {c : Chart p f} {π : T ⟶ U}
  (g : Localization.Away f →+* Localization.Away f') (hg : Function.Injective g)
  (G : CurveAJ (baseFibreπ c π (algebraMap (Localization.Away f)
    (FractionRing (Localization.Away f)))))
  (𝒥 : Over (Spec (CommRingCat.of (Localization.Away f')))) [GrpObj 𝒥] [IsCommMonObj 𝒥]
  [IsAbelianScheme 𝒥] (E : GenericIso c π G g 𝒥)

/-- `Frac A → Frac A'` induced by `g`. -/
def lam : FractionRing (Localization.Away f) →+* FractionRing (Localization.Away f') :=
  IsFractionRing.lift (g := (algebraMap (Localization.Away f') (FractionRing (Localization.Away f'))).comp g)
    ((IsFractionRing.injective _ _).comp hg)

theorem lam_comp : (lam g hg).comp (algebraMap (Localization.Away f) (FractionRing (Localization.Away f))) =
    (algebraMap (Localization.Away f') (FractionRing (Localization.Away f'))).comp g :=
  IsLocalization.lift_comp _

theorem hφχ {L : Type u} [Field L] (χ : FractionRing (Localization.Away f') →+* L) :
    (χ.comp (lam g hg)).comp (algebraMap (Localization.Away f) (FractionRing (Localization.Away f))) =
      (χ.comp (algebraMap (Localization.Away f') (FractionRing (Localization.Away f')))).comp g := by
  rw [RingHom.comp_assoc, lam_comp, ← RingHom.comp_assoc]

include E in
/-- **Weil's theorem for the generic fibre**: the natural field-point isomorphisms `E` come from an
isomorphism of abelian varieties `𝒥_{K'} ≅ (G.J)_{K'}` over `K' = Frac A'`. -/
theorem exists_weil :
    letI : Algebra (FractionRing (Localization.Away f)) (FractionRing (Localization.Away f')) :=
      (lam g hg).toAlgebra
    ∃ Θ : restrictGrpObj (FractionRing (Localization.Away f')) 𝒥 ≅
        restrictGrpObj (FractionRing (Localization.Away f')) G.J,
      IsMonHom Θ.hom ∧ ∀ {L : Type u} [Field L] (χ : FractionRing (Localization.Away f') →+* L)
        (w : PtsAt (restrictGrpObj (FractionRing (Localization.Away f')) 𝒥) χ),
        restrictPts G.J χ (w ≫ Θ.hom) =
          E.e (χ.comp (algebraMap (Localization.Away f') (FractionRing (Localization.Away f'))))
            (χ.comp (lam g hg)) (hφχ g hg χ) (restrictPts 𝒥 χ w) := by
  letI : Algebra (FractionRing (Localization.Away f)) (FractionRing (Localization.Away f')) :=
    (lam g hg).toAlgebra
  haveI := isAbelianVariety_generic' 𝒥
  haveI := isAbelianVariety_restrict (K' := FractionRing (Localization.Away f')) G.J
  let θ : ∀ {L : Type u} [Field L] (χ : FractionRing (Localization.Away f') →+* L),
      PtsAt (restrictGrpObj (FractionRing (Localization.Away f')) 𝒥) χ ≃*
        PtsAt (restrictGrpObj (FractionRing (Localization.Away f')) G.J) χ :=
    fun {L} _ χ => ((restrictPts 𝒥 χ).trans (E.e _ (χ.comp (lam g hg)) (hφχ g hg χ))).trans
      (restrictPts G.J χ).symm
  have hθ : ∀ {L L' : Type u} [Field L] [Field L'] (ρ : L →+* L') (χ : _ →+* L) (χ' : _ →+* L')
      (h : ρ.comp χ = χ') (w : PtsAt (restrictGrpObj (FractionRing (Localization.Away f')) 𝒥) χ),
      θ χ' (PtsAt.map _ ρ h w) = PtsAt.map _ ρ h (θ χ w) := by
    intro L L' _ _ ρ χ χ' h w
    have h1 : ∀ {M : Type u} [Field M] (ξ : _ →+* M)
        (v : PtsAt (restrictGrpObj (FractionRing (Localization.Away f')) 𝒥) ξ),
        restrictPts G.J ξ (θ ξ v) =
          E.e (ξ.comp (algebraMap (Localization.Away f') (FractionRing (Localization.Away f'))))
            (ξ.comp (lam g hg)) (hφχ g hg ξ) (restrictPts 𝒥 ξ v) := by
      intro M _ ξ v
      simp [θ]
    apply (restrictPts G.J χ').injective
    rw [h1, restrictPts_map G.J ρ (by rw [h]) (θ χ w), h1, restrictPts_map 𝒥 ρ h w]
    exact E.natural ρ _ _ (hφχ g hg χ) _ _ (hφχ g hg χ') _ _ _
  obtain ⟨Θ, hΘ, hΘθ⟩ := weil_iso_of_pts_aux _ _ θ hθ
  refine ⟨Θ, hΘ, fun χ w => ?_⟩
  rw [← hΘθ χ w]
  simp [θ]


include E in
/-- `exists_weil` with the structure maps presented by equations. -/
theorem exists_weil' :
    letI : Algebra (FractionRing (Localization.Away f)) (FractionRing (Localization.Away f')) :=
      (lam g hg).toAlgebra
    ∃ Θ : restrictGrpObj (FractionRing (Localization.Away f')) 𝒥 ≅
        restrictGrpObj (FractionRing (Localization.Away f')) G.J,
      IsMonHom Θ.hom ∧ ∀ {L : Type u} [Field L] (χ : FractionRing (Localization.Away f') →+* L)
        (w : PtsAt (restrictGrpObj (FractionRing (Localization.Away f')) 𝒥) χ)
        (ψ' : Localization.Away f' →+* L) (φ' : FractionRing (Localization.Away f) →+* L)
        (hψ' : χ.comp (algebraMap (Localization.Away f') (FractionRing (Localization.Away f'))) = ψ')
        (hφ' : χ.comp (algebraMap (FractionRing (Localization.Away f))
          (FractionRing (Localization.Away f'))) = φ')
        (h : φ'.comp (algebraMap (Localization.Away f) (FractionRing (Localization.Away f))) =
          ψ'.comp g),
        restrictPts' G.J χ φ' hφ' (w ≫ Θ.hom) = E.e ψ' φ' h (restrictPts' 𝒥 χ ψ' hψ' w) := by
  letI : Algebra (FractionRing (Localization.Away f)) (FractionRing (Localization.Away f')) :=
    (lam g hg).toAlgebra
  obtain ⟨Θ, hΘ, hW⟩ := exists_weil g hg G 𝒥 E
  refine ⟨Θ, hΘ, ?_⟩
  intro L _ χ w ψ' φ' hψ' hφ' h
  subst hψ' hφ'
  exact hW χ w

theorem restrictPts'_left {R₁ R₂ T : Type u} [CommRing R₁] [CommRing R₂] [CommRing T] [Algebra R₁ R₂]
    (𝒢 : Over (Spec (CommRingCat.of R₁))) [GrpObj 𝒢] (ψ : R₂ →+* T) (ψ₁ : R₁ →+* T)
    (hψ : ψ.comp (algebraMap R₁ R₂) = ψ₁) (w : PtsAt (restrictGrpObj R₂ 𝒢) ψ) :
    (restrictPts' 𝒢 ψ ψ₁ hψ w).left = w.left ≫ pullback.fst 𝒢.hom (specAlg R₁ R₂) := by
  subst hψ
  exact restrictPts_left 𝒢 w

end Weil




section Prod

variable {k : Type u} [Field k] {U T : Scheme.{u}} {p : U ⟶ Spec (CommRingCat.of k)} {f f' : k[X]}
  [IsDomain (Localization.Away f)] (c : Chart p f) (c' : Chart p f') (π : T ⟶ U)
  (g : Localization.Away f →+* Localization.Away f')
  (hc : c'.ι = Spec.map (CommRingCat.ofHom g) ≫ c.ι)
  {R : Type u} [CommRing R] [Algebra (Localization.Away f') R]
  (ρ0 : FractionRing (Localization.Away f) →+* R)
  (hρ0 : ρ0.comp (algebraMap (Localization.Away f) (FractionRing (Localization.Away f))) =
    (algebraMap (Localization.Away f') R).comp g)

include hc hρ0 in
theorem spec_eq : Spec.map (CommRingCat.ofHom ρ0) ≫
    (Spec.map (CommRingCat.ofHom (algebraMap (Localization.Away f)
      (FractionRing (Localization.Away f)))) ≫ c.ι) =
    Spec.map (CommRingCat.ofHom (algebraMap (Localization.Away f') R)) ≫ c'.ι := by
  have h : CommRingCat.ofHom (algebraMap (Localization.Away f)
      (FractionRing (Localization.Away f))) ≫ CommRingCat.ofHom ρ0 =
      CommRingCat.ofHom g ≫ CommRingCat.ofHom (algebraMap (Localization.Away f') R) := by
    ext x; exact RingHom.congr_fun hρ0 x
  rw [hc, ← Category.assoc, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp, h]

/-- The generic point `Spec K → U` of the chart `c`. -/
abbrev yK : Spec (CommRingCat.of (FractionRing (Localization.Away f))) ⟶ U :=
  Spec.map (CommRingCat.ofHom (algebraMap (Localization.Away f)
    (FractionRing (Localization.Away f)))) ≫ c.ι

/-- `C_R` with `C = T_K`, spelled out as an iterated pullback. -/
abbrev CR : Scheme.{u} := pullback (pullback.snd π (yK c)) (Spec.map (CommRingCat.ofHom ρ0))

/-- `C_R → T_R`. -/
def relHom : CR c π ρ0 ⟶ relFibre c' π (algebraMap (Localization.Away f') R) :=
  pullback.lift (pullback.fst _ _ ≫ pullback.fst π (yK c)) (pullback.snd _ _) (by
    rw [Category.assoc, pullback.condition, ← Category.assoc, pullback.condition, Category.assoc,
      spec_eq c c' g hc ρ0 hρ0])

/-- `T_R → C_R`. -/
def relInv : relFibre c' π (algebraMap (Localization.Away f') R) ⟶ CR c π ρ0 :=
  pullback.lift
    (pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ Spec.map (CommRingCat.ofHom ρ0)) (by
      rw [pullback.condition, Category.assoc, spec_eq c c' g hc ρ0 hρ0]))
    (pullback.snd _ _) (pullback.lift_snd _ _ _)

@[reassoc]
theorem relHom_snd : relHom c c' π g hc ρ0 hρ0 ≫ relπ c' π (algebraMap (Localization.Away f') R) =
    pullback.snd _ _ := pullback.lift_snd _ _ _

@[reassoc]
theorem relInv_snd : relInv c c' π g hc ρ0 hρ0 ≫ pullback.snd _ _ =
    relπ c' π (algebraMap (Localization.Away f') R) := pullback.lift_snd _ _ _

@[reassoc]
theorem relHom_fst : relHom c c' π g hc ρ0 hρ0 ≫ pullback.fst π _ =
    pullback.fst _ _ ≫ pullback.fst π (yK c) := pullback.lift_fst _ _ _

@[reassoc]
theorem relInv_fst_fst : relInv c c' π g hc ρ0 hρ0 ≫ pullback.fst _ _ ≫ pullback.fst π (yK c) =
    pullback.fst π _ := by
  unfold relInv
  rw [← Category.assoc, pullback.lift_fst, pullback.lift_fst]

@[reassoc]
theorem relInv_fst_snd : relInv c c' π g hc ρ0 hρ0 ≫ pullback.fst _ _ ≫ pullback.snd π (yK c) =
    pullback.snd π _ ≫ Spec.map (CommRingCat.ofHom ρ0) := by
  unfold relInv
  rw [← Category.assoc, pullback.lift_fst, pullback.lift_snd]

theorem relHom_relInv : relHom c c' π g hc ρ0 hρ0 ≫ relInv c c' π g hc ρ0 hρ0 = 𝟙 _ := by
  apply pullback.hom_ext
  · apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, relInv_fst_fst, relHom_fst]
      simp
    · rw [Category.assoc, Category.assoc, relInv_fst_snd, ← Category.assoc, relHom_snd]
      simp [pullback.condition]
  · rw [Category.assoc, relInv_snd, relHom_snd]
    simp

theorem relInv_relHom : relInv c c' π g hc ρ0 hρ0 ≫ relHom c c' π g hc ρ0 hρ0 = 𝟙 _ := by
  apply pullback.hom_ext
  · rw [Category.assoc, relHom_fst]
    simp [relInv_fst_fst]
  · rw [Category.assoc, relHom_snd, relInv_snd]
    simp

/-- `C_R ≅ T_R`. -/
def relIso : CR c π ρ0 ≅ relFibre c' π (algebraMap (Localization.Away f') R) :=
  ⟨relHom c c' π g hc ρ0 hρ0, relInv c c' π g hc ρ0 hρ0, relHom_relInv c c' π g hc ρ0 hρ0,
    relInv_relHom c c' π g hc ρ0 hρ0⟩


variable (𝒥 : Over (Spec (CommRingCat.of (Localization.Away f')))) [GrpObj 𝒥]

/-- `C_R ×_R 𝒥_R`. -/
abbrev PG : Scheme.{u} :=
  pullback (pullback.snd (pullback.snd π (yK c)) (Spec.map (CommRingCat.ofHom ρ0)))
    (restrictGrpObj R 𝒥).hom

/-- `X_R ⟶ C_R ×_R 𝒥_R`. -/
def prodHom : prodScheme c' π 𝒥 R ⟶ PG c π ρ0 𝒥 :=
  pullback.lift (pullback.fst _ _ ≫ relInv c c' π g hc ρ0 hρ0) (pullback.snd _ _) (by
    rw [Category.assoc, relInv_snd]; exact pullback.condition)

/-- `C_R ×_R 𝒥_R ⟶ X_R`. -/
def prodInv : PG c π ρ0 𝒥 ⟶ prodScheme c' π 𝒥 R :=
  pullback.lift (pullback.fst _ _ ≫ relHom c c' π g hc ρ0 hρ0) (pullback.snd _ _) (by
    rw [Category.assoc, relHom_snd]; exact pullback.condition)

@[reassoc]
theorem prodHom_fst : prodHom c c' π g hc ρ0 hρ0 𝒥 ≫ pullback.fst _ _ =
    pullback.fst _ _ ≫ relInv c c' π g hc ρ0 hρ0 := pullback.lift_fst _ _ _

@[reassoc]
theorem prodHom_snd : prodHom c c' π g hc ρ0 hρ0 𝒥 ≫ pullback.snd _ _ = pullback.snd _ _ :=
  pullback.lift_snd _ _ _

@[reassoc]
theorem prodInv_fst : prodInv c c' π g hc ρ0 hρ0 𝒥 ≫ pullback.fst _ _ =
    pullback.fst _ _ ≫ relHom c c' π g hc ρ0 hρ0 := pullback.lift_fst _ _ _

@[reassoc]
theorem prodInv_snd : prodInv c c' π g hc ρ0 hρ0 𝒥 ≫ pullback.snd _ _ = pullback.snd _ _ :=
  pullback.lift_snd _ _ _

/-- `X_R ≅ C_R ×_R 𝒥_R`. -/
def prodIso : prodScheme c' π 𝒥 R ≅ PG c π ρ0 𝒥 :=
  ⟨prodHom c c' π g hc ρ0 hρ0 𝒥, prodInv c c' π g hc ρ0 hρ0 𝒥, by
    apply pullback.hom_ext
    · rw [Category.assoc, prodInv_fst, ← Category.assoc, prodHom_fst, Category.assoc,
        relInv_relHom]; simp
    · rw [Category.assoc, prodInv_snd, prodHom_snd]; simp, by
    apply pullback.hom_ext
    · rw [Category.assoc, prodHom_fst, ← Category.assoc, prodInv_fst, Category.assoc,
        relHom_relInv]; simp
    · rw [Category.assoc, prodHom_snd, prodInv_snd]; simp⟩

end Prod



section Key

variable {k : Type u} [Field k] {U T : Scheme.{u}} {p : U ⟶ Spec (CommRingCat.of k)} {f f' : k[X]}
  [IsDomain (Localization.Away f)] (c : Chart p f) (c' : Chart p f') (π : T ⟶ U)
  (g : Localization.Away f →+* Localization.Away f')
  (hc : c'.ι = Spec.map (CommRingCat.ofHom g) ≫ c.ι)
  (𝒥 : Over (Spec (CommRingCat.of (Localization.Away f')))) [GrpObj 𝒥]
  {R : Type u} [CommRing R] [Algebra (Localization.Away f') R]
  (ρ0 : FractionRing (Localization.Away f) →+* R)
  (hρ0 : ρ0.comp (algebraMap (Localization.Away f) (FractionRing (Localization.Away f))) =
    (algebraMap (Localization.Away f') R).comp g)
  {L : Type u} [Field L] (β : R →+* L)

@[reassoc]
theorem extIso_hom_fst (ψ : Localization.Away f' →+* L)
    (φ : FractionRing (Localization.Away f) →+* L)
    (hφ : φ.comp (algebraMap (Localization.Away f) (FractionRing (Localization.Away f))) =
      ψ.comp g) :
    (extIso c c' π g hc ψ φ hφ).hom ≫ pullback.fst π (Spec.map (CommRingCat.ofHom ψ) ≫ c'.ι) =
      pullback.fst (pullback.snd π (yK c)) (Spec.map (CommRingCat.ofHom φ)) ≫
        pullback.fst π (yK c) := by
  unfold extIso fibreExtIso
  erw [Iso.trans_hom, Iso.trans_hom, Category.assoc, Category.assoc, pullback.congrHom_hom,
    pullback.lift_fst, Category.comp_id]
  erw [pullback.lift_fst, Category.comp_id]
  exact pullbackLeftPullbackSndIso_hom_fst π (yK c) (Spec.map (CommRingCat.ofHom φ))


include hρ0 in
theorem hφβ : (β.comp ρ0).comp (algebraMap (Localization.Away f) (FractionRing (Localization.Away f))) =
    (β.comp (algebraMap (Localization.Away f') R)).comp g := by
  rw [RingHom.comp_assoc, hρ0, ← RingHom.comp_assoc]

/-- `C_L → X_R` : the classifying map `cls_β(b)` precomposed with `C_L ≅ T_ψ`. -/
def clsExt (b : PtsAt 𝒥 (β.comp (algebraMap (Localization.Away f') R))) :
    extCurve (pullback.snd π (yK c)) (β.comp ρ0) ⟶ prodScheme c' π 𝒥 R :=
  (extIso c c' π g hc (β.comp (algebraMap (Localization.Away f') R)) (β.comp ρ0)
    (hφβ g ρ0 hρ0 β)).hom ≫ clsMap c' π 𝒥 β b

include hc hρ0 in
theorem clsExt_pT (b : PtsAt 𝒥 (β.comp (algebraMap (Localization.Away f') R))) :
    clsExt c c' π g hc 𝒥 ρ0 hρ0 β b ≫ pT c' π 𝒥 R =
      pullback.fst _ _ ≫ pullback.fst π (yK c) := by
  have hT : clsMap c' π 𝒥 β b ≫ pT c' π 𝒥 R =
      baseFibreι c' π (β.comp (algebraMap (Localization.Away f') R)) :=
    clsMapFor_pT c' π 𝒥 β _ rfl b
  have i1 := extIso_hom_fst c c' π g hc (β.comp (algebraMap (Localization.Away f') R))
    (β.comp ρ0) (hφβ g ρ0 hρ0 β)
  unfold clsExt
  exact (Category.assoc _ _ _).trans ((congrArg (fun m => (extIso c c' π g hc
    (β.comp (algebraMap (Localization.Away f') R)) (β.comp ρ0) (hφβ g ρ0 hρ0 β)).hom ≫ m) hT).trans i1)

include hc hρ0 in
theorem clsExt_pR (b : PtsAt 𝒥 (β.comp (algebraMap (Localization.Away f') R))) :
    clsExt c c' π g hc 𝒥 ρ0 hρ0 β b ≫ pR c' π 𝒥 R =
      pullback.snd _ _ ≫ Spec.map (CommRingCat.ofHom β) := by
  have hR : clsMap c' π 𝒥 β b ≫ pR c' π 𝒥 R =
      baseFibreπ c' π (β.comp (algebraMap (Localization.Away f') R)) ≫
        Spec.map (CommRingCat.ofHom β) :=
    clsMapFor_pR c' π 𝒥 β _ rfl b
  have i2 := extIso_hom_comp c c' π g hc (β.comp (algebraMap (Localization.Away f') R))
    (β.comp ρ0) (hφβ g ρ0 hρ0 β)
  unfold clsExt
  exact (Category.assoc _ _ _).trans ((congrArg (fun m => (extIso c c' π g hc
    (β.comp (algebraMap (Localization.Away f') R)) (β.comp ρ0) (hφβ g ρ0 hρ0 β)).hom ≫ m) hR).trans
    ((Category.assoc _ _ _).symm.trans (congrArg (fun m => m ≫ Spec.map (CommRingCat.ofHom β)) i2)))

include hc hρ0 in
theorem clsExt_snd (b : PtsAt 𝒥 (β.comp (algebraMap (Localization.Away f') R))) :
    clsExt c c' π g hc 𝒥 ρ0 hρ0 β b ≫ pullback.snd _ _ =
      pullback.snd _ _ ≫ ((restrictPts 𝒥 β).symm b).left := by
  have e2 : clsMap c' π 𝒥 β b ≫ pullback.snd _ _ =
      baseFibreπ c' π (β.comp (algebraMap (Localization.Away f') R)) ≫
        ((restrictPts 𝒥 β).symm b).left := pullback.lift_snd _ _ _
  have i2 := extIso_hom_comp c c' π g hc (β.comp (algebraMap (Localization.Away f') R))
    (β.comp ρ0) (hφβ g ρ0 hρ0 β)
  unfold clsExt
  exact (Category.assoc _ _ _).trans ((congrArg (fun m => (extIso c c' π g hc
    (β.comp (algebraMap (Localization.Away f') R)) (β.comp ρ0) (hφβ g ρ0 hρ0 β)).hom ≫ m) e2).trans
    ((Category.assoc _ _ _).symm.trans
      (congrArg (fun m => m ≫ ((restrictPts 𝒥 β).symm b).left) i2)))

variable {𝒥} in
theorem prodHom_T : prodHom c c' π g hc ρ0 hρ0 𝒥 ≫ pullback.fst _ _ ≫
    pullback.fst (pullback.snd π (yK c)) (Spec.map (CommRingCat.ofHom ρ0)) ≫
      pullback.fst π (yK c) = pT c' π 𝒥 R := by
  rw [prodHom_fst_assoc, relInv_fst_fst]; rfl

variable {𝒥} in
theorem prodHom_K : prodHom c c' π g hc ρ0 hρ0 𝒥 ≫ pullback.fst _ _ ≫
    pullback.fst (pullback.snd π (yK c)) (Spec.map (CommRingCat.ofHom ρ0)) ≫
      pullback.snd π (yK c) = pR c' π 𝒥 R ≫ Spec.map (CommRingCat.ofHom ρ0) := by
  rw [prodHom_fst_assoc, relInv_fst_snd]; rfl

variable {𝒥} in
theorem prodHom_R : prodHom c c' π g hc ρ0 hρ0 𝒥 ≫ pullback.fst _ _ ≫
    pullback.snd (pullback.snd π (yK c)) (Spec.map (CommRingCat.ofHom ρ0)) = pR c' π 𝒥 R := by
  rw [prodHom_fst_assoc, relInv_snd]; rfl

theorem sectionOver (b : PtsAt 𝒥 (β.comp (algebraMap (Localization.Away f') R))) :
    ((restrictPts 𝒥 β).symm b).left ≫ (restrictGrpObj R 𝒥).hom =
      Spec.map (CommRingCat.ofHom β) := Over.w _

include hc hρ0 in
theorem key_eq (b : PtsAt 𝒥 (β.comp (algebraMap (Localization.Away f') R))) :
    clsExt c c' π g hc 𝒥 ρ0 hρ0 β b ≫ prodHom c c' π g hc ρ0 hρ0 𝒥 =
      qx (pullback.snd π (yK c)) ρ0
        β (restrictGrpObj R 𝒥).hom ((restrictPts 𝒥 β).symm b).left (sectionOver 𝒥 β b) := by
  have hY0 : pullback.fst (pullback.snd π (yK c)) (Spec.map (CommRingCat.ofHom ρ0)) ≫
      pullback.snd π (yK c) = pullback.snd _ _ ≫ Spec.map (CommRingCat.ofHom ρ0) :=
    pullback.condition
  have q1 := qx_fst_fst (pullback.snd π (yK c)) ρ0 β (restrictGrpObj R 𝒥).hom
    ((restrictPts 𝒥 β).symm b).left (sectionOver 𝒥 β b)
  have q2 := qx_fst_snd (pullback.snd π (yK c)) ρ0 β (restrictGrpObj R 𝒥).hom
    ((restrictPts 𝒥 β).symm b).left (sectionOver 𝒥 β b)
  have q3 := qx_snd (pullback.snd π (yK c)) ρ0 β (restrictGrpObj R 𝒥).hom
    ((restrictPts 𝒥 β).symm b).left (sectionOver 𝒥 β b)
  have c1 := clsExt_pT c c' π g hc 𝒥 ρ0 hρ0 β b
  have c2 := clsExt_pR c c' π g hc 𝒥 ρ0 hρ0 β b
  have c3 := clsExt_snd c c' π g hc 𝒥 ρ0 hρ0 β b
  have p1 := prodHom_T c c' π g hc ρ0 hρ0 (𝒥 := 𝒥)
  have p2 := prodHom_K c c' π g hc ρ0 hρ0 (𝒥 := 𝒥)
  have p3 := prodHom_R c c' π g hc ρ0 hρ0 (𝒥 := 𝒥)
  have p4 := prodHom_snd c c' π g hc ρ0 hρ0 𝒥
  apply pullback.hom_ext
  · apply pullback.hom_ext
    · apply pullback.hom_ext
      · simp only [Category.assoc]
        rw [p1, c1, reassoc_of% q1]
      · simp only [Category.assoc]
        rw [p2, reassoc_of% c2, hY0, reassoc_of% q2]
    · simp only [Category.assoc]
      rw [p3, c2, q2]
  · simp only [Category.assoc]
    rw [p4, c3, q3]

end Key


section Core

variable {k : Type u} [Field k] {U T : Scheme.{u}} {j : U ⟶ P1 k} {π : T ⟶ U}

/-- The `m`-morphism `𝒥_R ⟶ G.J` obtained from the Weil isomorphism. -/
def mMor {f f' : k[X]} [IsDomain (Localization.Away f)] [IsDomain (Localization.Away f')]
    {c : Chart (j ≫ P1.toSpec k) f}
    (G : CurveAJ (baseFibreπ c π (algebraMap (Localization.Away f)
      (FractionRing (Localization.Away f)))))
    [Algebra (FractionRing (Localization.Away f)) (FractionRing (Localization.Away f'))]
    (𝒥 : Over (Spec (CommRingCat.of (Localization.Away f')))) [GrpObj 𝒥]
    {R : Type u} [CommRing R] [Algebra (Localization.Away f') R]
    (ρ1 : FractionRing (Localization.Away f') →+* R)
    (hρ1 : ρ1.comp (algebraMap (Localization.Away f') (FractionRing (Localization.Away f'))) =
      algebraMap (Localization.Away f') R)
    (Θ : restrictGrpObj (FractionRing (Localization.Away f')) 𝒥 ⟶
      restrictGrpObj (FractionRing (Localization.Away f')) G.J) :
    (restrictGrpObj R 𝒥).left ⟶ G.J.left :=
  jMap 𝒥 ρ1 hρ1 ≫ Θ.left ≫ pullback.fst G.J.hom
    (specAlg (FractionRing (Localization.Away f)) (FractionRing (Localization.Away f')))


theorem mMor_hom {f f' : k[X]} [IsDomain (Localization.Away f)] [IsDomain (Localization.Away f')]
    {c : Chart (j ≫ P1.toSpec k) f}
    (G : CurveAJ (baseFibreπ c π (algebraMap (Localization.Away f)
      (FractionRing (Localization.Away f)))))
    [Algebra (FractionRing (Localization.Away f)) (FractionRing (Localization.Away f'))]
    (𝒥 : Over (Spec (CommRingCat.of (Localization.Away f')))) [GrpObj 𝒥]
    {R : Type u} [CommRing R] [Algebra (Localization.Away f') R]
    (ρ1 : FractionRing (Localization.Away f') →+* R)
    (hρ1 : ρ1.comp (algebraMap (Localization.Away f') (FractionRing (Localization.Away f'))) =
      algebraMap (Localization.Away f') R)
    (Θ : restrictGrpObj (FractionRing (Localization.Away f')) 𝒥 ⟶
      restrictGrpObj (FractionRing (Localization.Away f')) G.J) :
    mMor G 𝒥 ρ1 hρ1 Θ ≫ G.J.hom = (restrictGrpObj R 𝒥).hom ≫
      Spec.map (CommRingCat.ofHom (ρ1.comp (algebraMap (FractionRing (Localization.Away f))
        (FractionRing (Localization.Away f'))))) := by
  have h1 : Θ.left ≫ (restrictGrpObj (FractionRing (Localization.Away f')) G.J).hom =
      (restrictGrpObj (FractionRing (Localization.Away f')) 𝒥).hom := Over.w Θ
  have h2 : pullback.fst G.J.hom (specAlg (FractionRing (Localization.Away f))
      (FractionRing (Localization.Away f'))) ≫ G.J.hom =
      (restrictGrpObj (FractionRing (Localization.Away f')) G.J).hom ≫
        specAlg (FractionRing (Localization.Away f)) (FractionRing (Localization.Away f')) :=
    pullback.condition
  have h3 : Θ.left ≫ ((restrictGrpObj (FractionRing (Localization.Away f')) G.J).hom ≫
      specAlg (FractionRing (Localization.Away f)) (FractionRing (Localization.Away f'))) =
      (restrictGrpObj (FractionRing (Localization.Away f')) 𝒥).hom ≫
        specAlg (FractionRing (Localization.Away f)) (FractionRing (Localization.Away f')) :=
    (Category.assoc _ _ _).symm.trans (congrArg (fun m => m ≫ specAlg (FractionRing
      (Localization.Away f)) (FractionRing (Localization.Away f'))) h1)
  calc mMor G 𝒥 ρ1 hρ1 Θ ≫ G.J.hom
      = jMap 𝒥 ρ1 hρ1 ≫ (Θ.left ≫ (pullback.fst G.J.hom (specAlg (FractionRing (Localization.Away f))
          (FractionRing (Localization.Away f'))) ≫ G.J.hom)) := by
        unfold mMor
        exact (Category.assoc _ _ _).trans (congrArg (fun m => jMap 𝒥 ρ1 hρ1 ≫ m)
          (Category.assoc _ _ _))
    _ = jMap 𝒥 ρ1 hρ1 ≫ (Θ.left ≫ ((restrictGrpObj (FractionRing (Localization.Away f')) G.J).hom ≫
          specAlg (FractionRing (Localization.Away f)) (FractionRing (Localization.Away f')))) :=
        congrArg (fun m => jMap 𝒥 ρ1 hρ1 ≫ Θ.left ≫ m) h2
    _ = jMap 𝒥 ρ1 hρ1 ≫ ((restrictGrpObj (FractionRing (Localization.Away f')) 𝒥).hom ≫
          specAlg (FractionRing (Localization.Away f)) (FractionRing (Localization.Away f'))) :=
        congrArg (fun m => jMap 𝒥 ρ1 hρ1 ≫ m) h3
    _ = (jMap 𝒥 ρ1 hρ1 ≫ (restrictGrpObj (FractionRing (Localization.Away f')) 𝒥).hom) ≫
          specAlg (FractionRing (Localization.Away f)) (FractionRing (Localization.Away f')) :=
        (Category.assoc _ _ _).symm
    _ = ((restrictGrpObj R 𝒥).hom ≫ Spec.map (CommRingCat.ofHom ρ1)) ≫
          specAlg (FractionRing (Localization.Away f)) (FractionRing (Localization.Away f')) :=
        congrArg (fun m => m ≫ specAlg (FractionRing (Localization.Away f))
          (FractionRing (Localization.Away f'))) (jMap_snd 𝒥 ρ1 hρ1)
    _ = _ := by
        rw [Category.assoc, specAlg, ← Spec.map_comp]
        rfl


/-- **(CORE)** Existence of a line bundle `PB` on `T_R ×_R 𝒥_R` classifying the generic isomorphism
`E`: `aj_G (b^*PB) = E b` for all field points.  `R` is a finite étale algebra over `Frac A` (via
`ρ1 ∘ lam`) with a section `σ` of `T`.  Proof: the Weil isomorphism (`exists_weil'`) gives the morphism
`m : 𝒥_R → G.J`; the universal line bundle (`exists_universal`) on `C_R ×_R 𝒥_R` pulled back along
`prodIso`; the classifying maps agree by `key_eq`. -/
theorem exists_core [CharZero k] (h : Setting k U T j π) {f : k[X]}
    (c : Chart (j ≫ P1.toSpec k) f) [IsDomain (Localization.Away f)]
    (G : CurveAJ (baseFibreπ c π (algebraMap (Localization.Away f)
      (FractionRing (Localization.Away f)))))
    {f' : k[X]} [IsDomain (Localization.Away f')] (c' : Chart (j ≫ P1.toSpec k) f')
    (g : Localization.Away f →+* Localization.Away f') (hg : Function.Injective g)
    (hc : c'.ι = Spec.map (CommRingCat.ofHom g) ≫ c.ι)
    (𝒥 : Over (Spec (CommRingCat.of (Localization.Away f')))) [GrpObj 𝒥] [IsCommMonObj 𝒥]
    [IsAbelianScheme 𝒥] (E : GenericIso c π G g 𝒥)
    {R : Type u} [CommRing R] [Algebra (Localization.Away f') R]
    (ρ1 : FractionRing (Localization.Away f') →+* R)
    (hρ1 : ρ1.comp (algebraMap (Localization.Away f') (FractionRing (Localization.Away f'))) =
      algebraMap (Localization.Away f') R)
    (hfe : IsField R ∧ EssFT (ρ1.comp (lam g hg)))
    (σ : Spec (CommRingCat.of R) ⟶ T)
    (hσ : σ ≫ π = Spec.map (CommRingCat.ofHom (algebraMap (Localization.Away f') R)) ≫ c'.ι) :
    ∃ PB : (prodScheme c' π 𝒥 R).picardGroup, CoreSpec c c' π g hc G 𝒥 E PB := by
  letI : Algebra (FractionRing (Localization.Away f)) (FractionRing (Localization.Away f')) :=
    (lam g hg).toAlgebra
  obtain ⟨Θ, hΘ, hW⟩ := exists_weil' g hg G 𝒥 E
  set ρ0 : FractionRing (Localization.Away f) →+* R := ρ1.comp (lam g hg) with hρ0def
  have hρ0 : ρ0.comp (algebraMap (Localization.Away f) (FractionRing (Localization.Away f))) =
      (algebraMap (Localization.Away f') R).comp g := by
    rw [hρ0def, RingHom.comp_assoc, lam_comp, ← RingHom.comp_assoc, hρ1]
  obtain ⟨h1, h2, h3⟩ := baseFibre_hyps_bridge h (yK c)
  haveI : LocallyOfFiniteType (restrictGrpObj R 𝒥).hom :=
    inferInstanceAs (LocallyOfFiniteType (pullback.snd 𝒥.hom _))
  haveI : QuasiCompact (restrictGrpObj R 𝒥).hom :=
    inferInstanceAs (QuasiCompact (pullback.snd 𝒥.hom _))
  let m := mMor G 𝒥 ρ1 hρ1 Θ.hom
  have hm : m ≫ G.J.hom = (restrictGrpObj R 𝒥).hom ≫ Spec.map (CommRingCat.ofHom ρ0) :=
    mMor_hom G 𝒥 ρ1 hρ1 Θ.hom
  let τ : Spec (CommRingCat.of R) ⟶ baseFibre c π (algebraMap (Localization.Away f)
      (FractionRing (Localization.Away f))) :=
    pullback.lift σ (Spec.map (CommRingCat.ofHom ρ0)) (by
      rw [hσ, spec_eq c c' g hc ρ0 hρ0])
  have hτ : τ ≫ baseFibreπ c π (algebraMap (Localization.Away f)
      (FractionRing (Localization.Away f))) = Spec.map (CommRingCat.ofHom ρ0) :=
    pullback.lift_snd _ _ _
  obtain ⟨N, hN⟩ := exists_universal (baseFibreπ c π (algebraMap (Localization.Away f)
    (FractionRing (Localization.Away f)))) ρ0 (restrictGrpObj R 𝒥).hom h1 h2 h3 G
    hfe τ hτ m hm
  let N' : (PG c π ρ0 𝒥).picardGroup := N
  refine ⟨pullbackPicardHom (prodHom c c' π g hc ρ0 hρ0 𝒥) N', ?_⟩
  intro L _ β ψ hβ φ hφ hφE b
  subst hβ
  have hφeq : φ = β.comp ρ0 := by
    refine IsLocalization.ringHom_ext (nonZeroDivisors (Localization.Away f)) ?_
    rw [hφ]
    exact (hφβ g ρ0 hρ0 β).symm
  subst hφeq
  have hx := sectionOver 𝒥 β b
  obtain ⟨hmem, hAJ⟩ := hN β hφE ((restrictPts 𝒥 β).symm b).left hx
  have hcls : pullbackPicardHom (extIso c c' π g hc (β.comp (algebraMap (Localization.Away f') R))
      (β.comp ρ0) hφ).hom
      (cls c' π 𝒥 (pullbackPicardHom (prodHom c c' π g hc ρ0 hρ0 𝒥) N') β b) =
      pullbackPicardHom (qx (pullback.snd π (yK c)) ρ0 β (restrictGrpObj R 𝒥).hom
        ((restrictPts 𝒥 β).symm b).left hx) N' := by
    have e1 : pullbackPicardHom (clsExt c c' π g hc 𝒥 ρ0 hρ0 β b ≫
        prodHom c c' π g hc ρ0 hρ0 𝒥) N' =
        pullbackPicardHom (extIso c c' π g hc (β.comp (algebraMap (Localization.Away f') R))
          (β.comp ρ0) hφ).hom
        (cls c' π 𝒥 (pullbackPicardHom (prodHom c c' π g hc ρ0 hρ0 𝒥) N') β b) :=
      (pullbackPicardHom_comp_apply _ _ _).trans (pullbackPicardHom_comp_apply _ _ _)
    exact e1.symm.trans (congrArg (fun m => pullbackPicardHom m N')
      (key_eq c c' π g hc 𝒥 ρ0 hρ0 β b))
  have hpt : ptOf ρ0 β (restrictGrpObj R 𝒥).hom m hm ((restrictPts 𝒥 β).symm b).left hx =
      E.e (β.comp (algebraMap (Localization.Away f') R)) (β.comp ρ0) hφ b := by
    let χ : FractionRing (Localization.Away f') →+* L := β.comp ρ1
    have hψ' : χ.comp (algebraMap (Localization.Away f') (FractionRing (Localization.Away f'))) =
        β.comp (algebraMap (Localization.Away f') R) := by
      rw [RingHom.comp_assoc, hρ1]
    have hφ' : χ.comp (algebraMap (FractionRing (Localization.Away f))
        (FractionRing (Localization.Away f'))) = β.comp ρ0 := by
      rw [RingHom.comp_assoc]; rfl
    let w : PtsAt (restrictGrpObj (FractionRing (Localization.Away f')) 𝒥) χ :=
      Over.homMk (((restrictPts 𝒥 β).symm b).left ≫ jMap 𝒥 ρ1 hρ1) (by
        show _ = Spec.map (CommRingCat.ofHom χ)
        rw [Category.assoc, jMap_snd, ← Category.assoc, hx, ← Spec.map_comp]
        rfl)
    have key := hW χ w _ _ hψ' hφ' hφ
    have e1 : restrictPts' 𝒥 χ _ hψ' w = b := by
      apply Over.OverMorphism.ext
      rw [restrictPts'_left]
      have hb := restrictPts_left 𝒥 (R₂ := R) (ψ := β) ((restrictPts 𝒥 β).symm b)
      rw [MulEquiv.apply_symm_apply] at hb
      rw [hb]
      exact (Category.assoc _ _ _).trans (congrArg (fun m => ((restrictPts 𝒥 β).symm b).left ≫ m)
        (jMap_fst 𝒥 ρ1 hρ1))
    have e2 : restrictPts' G.J χ _ hφ' (w ≫ Θ.hom) =
        ptOf ρ0 β (restrictGrpObj R 𝒥).hom m hm ((restrictPts 𝒥 β).symm b).left hx := by
      apply Over.OverMorphism.ext
      rw [restrictPts'_left]
      simp only [Over.comp_left, Over.homMk_left, w, ptOf, m, mMor, Category.assoc]
      exact Category.assoc _ _ _
    rw [← e2, key, e1]
  have i2 := extIso_hom_comp c c' π g hc (β.comp (algebraMap (Localization.Away f') R))
    (β.comp ρ0) hφ
  have hmem' : pullbackPicardHom (extIso c c' π g hc (β.comp (algebraMap (Localization.Away f') R))
      (β.comp ρ0) hφ).hom
      (cls c' π 𝒥 (pullbackPicardHom (prodHom c c' π g hc ρ0 hρ0 𝒥) N') β b) ∈
      picDegZero (extCurveπ (baseFibreπ c π (algebraMap (Localization.Away f)
        (FractionRing (Localization.Away f)))) (β.comp ρ0)) := by
    rw [hcls]; exact hmem
  have hmem2 : cls c' π 𝒥 (pullbackPicardHom (prodHom c c' π g hc ρ0 hρ0 𝒥) N') β b ∈
      picDegZero (baseFibreπ c' π (β.comp (algebraMap (Localization.Away f') R))) :=
    (mem_picDegZero_pullback_iff (extIso c c' π g hc
      (β.comp (algebraMap (Localization.Away f') R)) (β.comp ρ0) hφ).hom
      (baseFibreπ c' π (β.comp (algebraMap (Localization.Away f') R)))
      (extCurveπ (baseFibreπ c π (algebraMap (Localization.Away f)
        (FractionRing (Localization.Away f)))) (β.comp ρ0)) (extIso_hom_comp c c' π g hc _ _ hφ) _).1
      hmem'
  refine ⟨hmem2, ?_⟩
  calc Aj c c' π g hc G (β.comp (algebraMap (Localization.Away f') R)) (β.comp ρ0) hφ hφE
        (Multiplicative.ofAdd ⟨_, hmem2⟩)
      = G.aj (β.comp ρ0) hφE (Multiplicative.ofAdd ⟨_, hmem'⟩) := rfl
    _ = G.aj (β.comp ρ0) hφE (Multiplicative.ofAdd ⟨_, hmem⟩) := by
        congr 2
        exact Subtype.ext hcls
    _ = ptOf ρ0 β (restrictGrpObj R 𝒥).hom m hm ((restrictPts 𝒥 β).symm b).left hx := hAJ
    _ = _ := hpt

end Core


section Main

variable {k : Type u} [Field k] {U T : Scheme.{u}} {j : U ⟶ P1 k} {π : T ⟶ U}

/-- `B_K` is finite over `Frac A'` (it is the localization of the finite `A'_a`-module `B`). -/
theorem finite_BK_K1 {f' : k[X]} [IsDomain (Localization.Away f')]
    {c' : Chart (j ≫ P1.toSpec k) f'} (cov : CoverData c' π)
    (ρ1 : FractionRing (Localization.Away f') →+* BKc cov)
    (hρ1 : ρ1.comp (algebraMap (Localization.Away f') (FractionRing (Localization.Away f'))) =
      algebraMap (Localization.Away f') (BKc cov)) :
    letI := ρ1.toAlgebra
    Module.Finite (FractionRing (Localization.Away f')) (BKc cov) := by
  classical
  letI : Algebra (FractionRing (Localization.Away f')) (BKc cov) := ρ1.toAlgebra
  have hinj := cov.algebraMap_injective
  haveI := cov.isDomain
  haveI : IsDomain (BKc cov) := by
    refine IsLocalization.isDomain_localization (M := Algebra.algebraMapSubmonoid cov.B
      (nonZeroDivisors (Localization.Away f'))) ?_
    rintro _ ⟨s0, hs0, rfl⟩
    exact mem_nonZeroDivisors_of_ne_zero (fun h0 => nonZeroDivisors.ne_zero hs0
      (hinj (h0.trans (map_zero _).symm)))
  have hu : IsUnit (algebraMap (Localization.Away f') (FractionRing (Localization.Away f')) cov.a) :=
    isUnit_iff_ne_zero.2 (fun h0 => cov.ha (IsFractionRing.injective _ _ (h0.trans (map_zero _).symm)))
  let iota : Localization.Away cov.a →+* FractionRing (Localization.Away f') :=
    IsLocalization.Away.lift cov.a hu
  have hscal : ∀ c : Localization.Away cov.a,
      algebraMap cov.B (BKc cov) (algebraMap (Localization.Away cov.a) cov.B c) = ρ1 (iota c) := by
    have : (algebraMap cov.B (BKc cov)).comp (algebraMap (Localization.Away cov.a) cov.B) =
        ρ1.comp iota := by
      refine IsLocalization.ringHom_ext (Submonoid.powers cov.a) (RingHom.ext fun x => ?_)
      show algebraMap cov.B (BKc cov) (algebraMap (Localization.Away cov.a) cov.B
        (algebraMap (Localization.Away f') (Localization.Away cov.a) x)) =
        ρ1 (iota (algebraMap (Localization.Away f') (Localization.Away cov.a) x))
      rw [← IsScalarTower.algebraMap_apply (Localization.Away f') (Localization.Away cov.a) cov.B,
        ← IsScalarTower.algebraMap_apply (Localization.Away f') cov.B (BKc cov)]
      show _ = ρ1 (IsLocalization.Away.lift cov.a hu (algebraMap _ _ x))
      rw [IsLocalization.Away.lift_eq, ← RingHom.comp_apply ρ1, hρ1]
    exact fun c => RingHom.congr_fun this c
  let M := Algebra.algebraMapSubmonoid cov.B (nonZeroDivisors (Localization.Away f'))
  have hmk : ∀ s : M, ∃ u : FractionRing (Localization.Away f'),
      IsLocalization.mk' (BKc cov) (1 : cov.B) s = ρ1 u := by
    rintro ⟨_, s0, hs0, rfl⟩
    have hs0' : algebraMap (Localization.Away f') (FractionRing (Localization.Away f')) s0 ≠ 0 :=
      fun h0 => nonZeroDivisors.ne_zero hs0 (IsFractionRing.injective _ _ (h0.trans (map_zero _).symm))
    refine ⟨Inv.inv (algebraMap (Localization.Away f') (FractionRing (Localization.Away f')) s0), ?_⟩
    have hsp := IsLocalization.mk'_spec (BKc cov) (1 : cov.B)
      (⟨algebraMap (Localization.Away f') cov.B s0, s0, hs0, rfl⟩ : M)
    have hr : algebraMap cov.B (BKc cov) (algebraMap (Localization.Away f') cov.B s0) =
        ρ1 (algebraMap (Localization.Away f') (FractionRing (Localization.Away f')) s0) := by
      rw [← IsScalarTower.algebraMap_apply, ← hρ1]; rfl
    rw [map_one, hr] at hsp
    have hne : ρ1 (algebraMap (Localization.Away f') (FractionRing (Localization.Away f')) s0) ≠ 0 :=
      (map_ne_zero_iff _ ρ1.injective).2 hs0'
    refine (mul_left_inj' hne).1 ?_
    rw [hsp, ← map_mul, inv_mul_cancel₀ hs0', map_one]
  obtain ⟨t, ht⟩ := (Module.Finite.fg_top (R := Localization.Away cov.a) (M := cov.B))
  refine ⟨⟨t.image (algebraMap cov.B (BKc cov)), ?_⟩⟩
  rw [eq_top_iff]
  intro z _
  have hb : ∀ b : cov.B, algebraMap cov.B (BKc cov) b ∈
      Submodule.span (FractionRing (Localization.Away f'))
        ((t.image (algebraMap cov.B (BKc cov)) : Finset (BKc cov)) : Set (BKc cov)) := by
    intro b
    have hbt : b ∈ Submodule.span (Localization.Away cov.a) (t : Set cov.B) := by
      rw [ht]; trivial
    induction hbt using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hx))
    | zero => simp
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | smul c x _ hx =>
      rw [Algebra.smul_def, map_mul, hscal]
      exact Submodule.smul_mem _ (iota c) hx
  obtain ⟨⟨b, s⟩, rfl⟩ := IsLocalization.mk'_surjective M z
  obtain ⟨u, hu'⟩ := hmk s
  have : IsLocalization.mk' (BKc cov) b s = ρ1 u * algebraMap cov.B (BKc cov) b := by
    rw [IsLocalization.mk'_eq_mul_mk'_one, mul_comm, hu']
  show IsLocalization.mk' (BKc cov) b s ∈ _
  rw [this]
  exact Submodule.smul_mem _ u (hb b)

/-- `B_K` is a field, essentially of finite type over `Frac A` (a domain, finite over
`Frac A'`, which is essentially of finite type over `Frac A` via `lam`). -/
theorem field_essFT_BK {f f' : k[X]} [IsDomain (Localization.Away f)]
    [IsDomain (Localization.Away f')] {c : Chart (j ≫ P1.toSpec k) f}
    {c' : Chart (j ≫ P1.toSpec k) f'}
    (g : Localization.Away f →+* Localization.Away f') (hg : Function.Injective g)
    (hc : c'.ι = Spec.map (CommRingCat.ofHom g) ≫ c.ι) (cov : CoverData c' π)
    (ρ1 : FractionRing (Localization.Away f') →+* BKc cov)
    (hρ1 : ρ1.comp (algebraMap (Localization.Away f') (FractionRing (Localization.Away f'))) =
      algebraMap (Localization.Away f') (BKc cov)) :
    IsField (BKc cov) ∧ EssFT (ρ1.comp (lam g hg)) := by
  classical
  letI : Algebra (FractionRing (Localization.Away f')) (BKc cov) := ρ1.toAlgebra
  have hinj := cov.algebraMap_injective
  haveI := cov.isDomain
  haveI : IsDomain (BKc cov) := by
    refine IsLocalization.isDomain_localization (M := Algebra.algebraMapSubmonoid cov.B
      (nonZeroDivisors (Localization.Away f'))) ?_
    rintro _ ⟨s0, hs0, rfl⟩
    exact mem_nonZeroDivisors_of_ne_zero (fun h0 => nonZeroDivisors.ne_zero hs0
      (hinj (h0.trans (map_zero _).symm)))
  haveI hfin : Module.Finite (FractionRing (Localization.Away f')) (BKc cov) :=
    finite_BK_K1 cov ρ1 hρ1
  haveI : Algebra.IsIntegral (FractionRing (Localization.Away f')) (BKc cov) :=
    Algebra.IsIntegral.of_finite _ _
  have hfield : IsField (BKc cov) :=
    isField_of_isIntegral_of_isField' (Field.toIsField (FractionRing (Localization.Away f')))
  refine ⟨hfield, ?_⟩
  have e1 : EssFT ρ1 := essFT_of_finite ρ1 hfin
  have e2 : EssFT (lam g hg) := by
    letI : Algebra (FractionRing (Localization.Away f)) (FractionRing (Localization.Away f')) :=
      (lam g hg).toAlgebra
    haveI : IsScalarTower k (FractionRing (Localization.Away f))
        (FractionRing (Localization.Away f')) :=
      IsScalarTower.of_algebraMap_eq (fun x => by
        have h1 := RingHom.congr_fun (lam_comp g hg) (algebraMap k (Localization.Away f) x)
        have h2 := RingHom.congr_fun (g_comp_algebraMap c c' g hc) x
        rw [IsScalarTower.algebraMap_apply k (Localization.Away f') (FractionRing (Localization.Away f')),
          ← h2]
        rw [IsScalarTower.algebraMap_apply k (Localization.Away f) (FractionRing (Localization.Away f))]
        exact h1.symm)
    haveI : Algebra.EssFiniteType k (Localization.Away f') :=
      Algebra.EssFiniteType.comp k k[X] _
    haveI : IsScalarTower k (Localization.Away f') (FractionRing (Localization.Away f')) :=
      IsScalarTower.of_algebraMap_eq (fun x => rfl)
    haveI : Algebra.EssFiniteType (Localization.Away f') (FractionRing (Localization.Away f')) :=
      Algebra.EssFiniteType.of_isLocalization (FractionRing (Localization.Away f'))
        (nonZeroDivisors (Localization.Away f'))
    haveI : Algebra.EssFiniteType k (FractionRing (Localization.Away f')) :=
      Algebra.EssFiniteType.comp k (Localization.Away f') _
    exact Algebra.EssFiniteType.of_comp k (FractionRing (Localization.Away f)) _
  exact essFT_comp _ _ e2 e1

/-- `exists_generic_poincare` from the core statement. -/
theorem exists_generic_poincare_cov [CharZero k] (h : Setting k U T j π) {f : k[X]} (hf : f ≠ 0)
    (c : Chart (j ≫ P1.toSpec k) f) [IsDomain (Localization.Away f)]
    (G : CurveAJ (baseFibreπ c π (algebraMap (Localization.Away f)
      (FractionRing (Localization.Away f)))))
    {f' : k[X]} (hf' : f' ≠ 0) (c' : Chart (j ≫ P1.toSpec k) f')
    (g : Localization.Away f →+* Localization.Away f') (hg : Function.Injective g)
    (hc : c'.ι = Spec.map (CommRingCat.ofHom g) ≫ c.ι)
    (𝒥 : Over (Spec (CommRingCat.of (Localization.Away f')))) [GrpObj 𝒥] [IsCommMonObj 𝒥]
    [IsAbelianScheme 𝒥] (E : GenericIso c π G g 𝒥) (cov : CoverData c' π) :
    ∃ PBK : (prodScheme c' π 𝒥 (BKc cov)).picardGroup,
      (∀ {L : Type u} [Field L] (β : BKc cov →+* L),
        EssFT (β.comp (algebraMap (Localization.Away f') (BKc cov))) → GoodAt c' π 𝒥 PBK β) ∧
      (∀ {L : Type u} [Field L] (β β' : BKc cov →+* L) (ψ : Localization.Away f' →+* L)
        (hβ : β.comp (algebraMap (Localization.Away f') (BKc cov)) = ψ)
        (hβ' : β'.comp (algebraMap (Localization.Away f') (BKc cov)) = ψ),
        EssFT ψ → ∀ b : PtsAt 𝒥 ψ,
          clsFor c' π 𝒥 PBK β ψ hβ b = clsFor c' π 𝒥 PBK β' ψ hβ' b) := by
  haveI := isDomain_away hf'
  obtain ⟨ρ1, hρ1⟩ := exists_rho1 cov
  obtain ⟨PB, hPB⟩ := exists_core h c G c' g hg hc 𝒥 E ρ1 hρ1
    (field_essFT_BK g hg hc cov ρ1 hρ1) (σK cov) (σK_comp cov)
  exact ⟨PB, fun β hess => good_of_core c c' π g hg hc G 𝒥 E ρ1 hρ1 (σK cov) (σK_comp cov) PB hPB
      β hess,
    fun β β' ψ hβ hβ' hess b => inv_of_core c c' π g hg hc G 𝒥 E ρ1 hρ1 PB hPB β β' ψ hβ hβ' hess b⟩

end Main

end KLOS.Neron.Spec.R2.L2.Gen

end
