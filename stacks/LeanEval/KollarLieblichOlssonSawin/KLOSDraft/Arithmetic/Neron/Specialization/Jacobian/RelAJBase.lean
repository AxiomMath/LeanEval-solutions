module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.RelAJModel
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.FieldAJBridge

set_option maxSynthPendingDepth 3

/-!
# Base points: Abel–Jacobi maps from the Jacobian of a fibre over a point of the base

A `BasePoint` of `𝒥/Spec A'` is a field point `κ₀ : A' → κ` (the generic point or a closed point) with
a `CurveAJ` `G` of the fibre curve `T_{κ₀}` and a natural group isomorphism `𝒥(φ ∘ κ₀) ≅ G.J(φ)` for all
`φ : κ → L`.  It induces Abel–Jacobi maps `aj_ψ` for all `ψ = φ ∘ κ₀`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  Polynomial Stacks.SheafOfModules

universe u

namespace KLOS.Neron.Spec

section Fibre

variable {k : Type u} [Field k] {U T : Scheme.{u}} {p : U ⟶ Spec (CommRingCat.of k)} {f : k[X]}
  (c : Chart p f) (π : T ⟶ U)

theorem fibreExtIso_hom_ι {K L : Type u} [Field K] [Field L] (κ : Localization.Away f →+* K)
    (φ : K →+* L) :
    (fibreExtIso c π κ φ).hom ≫ baseFibreι c π (φ.comp κ) =
      extCurveι (baseFibreπ c π κ) φ ≫ baseFibreι c π κ := by
  unfold fibreExtIso
  simp only [Iso.trans_hom, Category.assoc]
  erw [pullback.congrHom_hom]
  have h1 := pullbackLeftPullbackSndIso_hom_fst π (Spec.map (CommRingCat.ofHom κ) ≫ c.ι)
    (Spec.map (CommRingCat.ofHom φ))
  simp only [baseFibreι, extCurveι, baseFibreπ, Category.assoc]
  erw [pullback.lift_fst, Category.comp_id]
  exact h1

/-- Transport of degree-zero classes between `T_{φ∘κ}` and `(T_κ)_L`. -/
def fibreAJEquiv {K L : Type u} [Field K] [Field L] (κ : Localization.Away f →+* K) (φ : K →+* L) :
    Multiplicative (picDegZero (baseFibreπ c π (φ.comp κ))) ≃*
      Multiplicative (picDegZero (extCurveπ (baseFibreπ c π κ) φ)) :=
  picDegZeroEquiv (fibreExtIso c π κ φ : _ ≅ baseFibre c π (φ.comp κ))
    (baseFibreπ c π (φ.comp κ)) _ (fibreExtIso_hom_comp c π κ φ)

theorem fibreAJEquiv_val {K L : Type u} [Field K] [Field L] (κ : Localization.Away f →+* K)
    (φ : K →+* L) (x : picDegZero (baseFibreπ c π (φ.comp κ))) :
    ((Multiplicative.toAdd (fibreAJEquiv c π κ φ (Multiplicative.ofAdd x)) : picDegZero _) :
      (extCurve (baseFibreπ c π κ) φ).picardGroup) =
      pullbackPicardHom (fibreExtIso c π κ φ).hom (x : (baseFibre c π (φ.comp κ)).picardGroup) :=
  rfl

/-- The comparison map between the extended curves induced by `ρ : L → L'`. -/
def extNatMap {K L L' : Type u} [Field K] [Field L] [Field L'] (κ : Localization.Away f →+* K)
    (φ : K →+* L) (ρ : L →+* L') (φ' : K →+* L') (h : ρ.comp φ = φ') :
    extCurve (baseFibreπ c π κ) φ' ⟶ extCurve (baseFibreπ c π κ) φ :=
  (fibreExtIso c π κ φ').hom ≫
    baseFibreMap c π ρ (by rw [← h]; rfl : ρ.comp (φ.comp κ) = φ'.comp κ) ≫
    (fibreExtIso c π κ φ).inv

theorem abstract_cond {C : Type*} [Category C] {E E' B B' Z : C} (a : E' ≅ B') (b : E ≅ B)
    (m : B' ⟶ B) (e : E ⟶ Z) (e' : E' ⟶ Z) (tB : B ⟶ Z) (tB' : B' ⟶ Z)
    (hb : b.hom ≫ tB = e) (ha : a.hom ≫ tB' = e') (hm : m ≫ tB = tB') :
    (a.hom ≫ m ≫ b.inv) ≫ e = e' := by
  rw [← hb, ← ha, ← hm]; simp

theorem extNatMap_π {K L L' : Type u} [Field K] [Field L] [Field L'] (κ : Localization.Away f →+* K)
    (φ : K →+* L) (ρ : L →+* L') (φ' : K →+* L') (h : ρ.comp φ = φ') :
    extNatMap c π κ φ ρ φ' h ≫ extCurveπ (baseFibreπ c π κ) φ =
      extCurveπ (baseFibreπ c π κ) φ' ≫ Spec.map (CommRingCat.ofHom ρ) :=
  abstract_cond (fibreExtIso c π κ φ') (fibreExtIso c π κ φ) _ _ _
    (baseFibreπ c π (φ.comp κ)) (baseFibreπ c π (φ'.comp κ) ≫ Spec.map (CommRingCat.ofHom ρ))
    (fibreExtIso_hom_comp c π κ φ)
    (by erw [← Category.assoc, fibreExtIso_hom_comp c π κ φ']; rfl) (baseFibreMap_π _ _ _ _)

theorem extNatMap_ι {K L L' : Type u} [Field K] [Field L] [Field L'] (κ : Localization.Away f →+* K)
    (φ : K →+* L) (ρ : L →+* L') (φ' : K →+* L') (h : ρ.comp φ = φ') :
    extNatMap c π κ φ ρ φ' h ≫ extCurveι (baseFibreπ c π κ) φ =
      extCurveι (baseFibreπ c π κ) φ' := by
  have hm := baseFibreMap_ι c π ρ (ψ := φ.comp κ) (ψ' := φ'.comp κ)
    (by rw [← h]; rfl : ρ.comp (φ.comp κ) = φ'.comp κ)
  have h1 : (extNatMap c π κ φ ρ φ' h ≫ extCurveι (baseFibreπ c π κ) φ) ≫ baseFibreι c π κ =
      extCurveι (baseFibreπ c π κ) φ' ≫ baseFibreι c π κ := by
    rw [Category.assoc]
    exact abstract_cond (fibreExtIso c π κ φ') (fibreExtIso c π κ φ)
      (baseFibreMap c π ρ (by rw [← h]; rfl : ρ.comp (φ.comp κ) = φ'.comp κ))
      (extCurveι (baseFibreπ c π κ) φ ≫ baseFibreι c π κ)
      (extCurveι (baseFibreπ c π κ) φ' ≫ baseFibreι c π κ)
      (baseFibreι c π (φ.comp κ)) (baseFibreι c π (φ'.comp κ))
      (fibreExtIso_hom_ι c π κ φ) (fibreExtIso_hom_ι c π κ φ') hm
  have h2 : (extNatMap c π κ φ ρ φ' h ≫ extCurveι (baseFibreπ c π κ) φ) ≫ baseFibreπ c π κ =
      extCurveι (baseFibreπ c π κ) φ' ≫ baseFibreπ c π κ := by
    have c1 : ∀ {M : Type u} [Field M] (ψ : K →+* M),
        extCurveι (baseFibreπ c π κ) ψ ≫ baseFibreπ c π κ =
          extCurveπ (baseFibreπ c π κ) ψ ≫ Spec.map (CommRingCat.ofHom ψ) :=
      fun ψ => pullback.condition
    rw [Category.assoc, c1 φ, ← Category.assoc, extNatMap_π, c1 φ', Category.assoc,
      ← Spec.map_comp]
    congr 2
    rw [← h]; rfl
  exact pullback.hom_ext h1 h2

theorem abstract_pt {C : Type*} [Category C] {E B Z Z' : C} (b : E ≅ B) (σ : Z ⟶ B)
    (eE : E ⟶ Z') (tB : B ⟶ Z') (hb : b.hom ≫ tB = eE) : (σ ≫ b.inv) ≫ eE = σ ≫ tB := by
  rw [← hb]; simp

theorem abstract_iso {C : Type*} [Category C] {E E' B B' : C} (a : E' ≅ B') (b : E ≅ B)
    (m : B' ⟶ B) : (a.hom ≫ m ≫ b.inv) ≫ b.hom = a.hom ≫ m := by simp

theorem extNatMap_comp_iso {K L L' : Type u} [Field K] [Field L] [Field L'] (κ : Localization.Away f →+* K)
    (φ : K →+* L) (ρ : L →+* L') (φ' : K →+* L') (h : ρ.comp φ = φ') :
    extNatMap c π κ φ ρ φ' h ≫ (fibreExtIso c π κ φ).hom =
      (fibreExtIso c π κ φ').hom ≫
        baseFibreMap c π ρ (by rw [← h]; rfl : ρ.comp (φ.comp κ) = φ'.comp κ) := by
  exact abstract_iso (fibreExtIso c π κ φ') (fibreExtIso c π κ φ) _

theorem fibreAJEquiv_natural {K L L' : Type u} [Field K] [Field L] [Field L'] (κ : Localization.Away f →+* K)
    (φ : K →+* L) (ρ : L →+* L') (φ' : K →+* L') (h : ρ.comp φ = φ')
    (xs : picDegZero (baseFibreπ c π (φ.comp κ))) (xs' : picDegZero (baseFibreπ c π (φ'.comp κ)))
    (hx : pullbackPicardHom (baseFibreMap c π ρ
      (by rw [← h]; rfl : ρ.comp (φ.comp κ) = φ'.comp κ)) (xs : (baseFibre c π (φ.comp κ)).picardGroup) =
      (xs' : (baseFibre c π (φ'.comp κ)).picardGroup)) :
    pullbackPicardHom (extNatMap c π κ φ ρ φ' h)
      ((Multiplicative.toAdd (fibreAJEquiv c π κ φ (Multiplicative.ofAdd xs)) : picDegZero _) :
        (extCurve (baseFibreπ c π κ) φ).picardGroup) =
      ((Multiplicative.toAdd (fibreAJEquiv c π κ φ' (Multiplicative.ofAdd xs')) : picDegZero _) :
        (extCurve (baseFibreπ c π κ) φ').picardGroup) := by
  rw [fibreAJEquiv_val, fibreAJEquiv_val]
  have k1 : pullbackPicardHom (extNatMap c π κ φ ρ φ' h)
      (pullbackPicardHom (fibreExtIso c π κ φ).hom (xs : (baseFibre c π (φ.comp κ)).picardGroup)) =
      pullbackPicardHom (extNatMap c π κ φ ρ φ' h ≫ (fibreExtIso c π κ φ).hom)
        (xs : (baseFibre c π (φ.comp κ)).picardGroup) :=
    (pullbackPicardHom_comp_apply _ _ _).symm
  have k2 : pullbackPicardHom ((fibreExtIso c π κ φ').hom ≫ baseFibreMap c π ρ
      (by rw [← h]; rfl : ρ.comp (φ.comp κ) = φ'.comp κ))
      (xs : (baseFibre c π (φ.comp κ)).picardGroup) =
      pullbackPicardHom (fibreExtIso c π κ φ').hom
        (pullbackPicardHom (baseFibreMap c π ρ
          (by rw [← h]; rfl : ρ.comp (φ.comp κ) = φ'.comp κ))
          (xs : (baseFibre c π (φ.comp κ)).picardGroup)) :=
    pullbackPicardHom_comp_apply _ _ _
  have k3 := congrArg (fun m => pullbackPicardHom m (xs : (baseFibre c π (φ.comp κ)).picardGroup))
    (extNatMap_comp_iso c π κ φ ρ φ' h)
  exact k1.trans (k3.trans (k2.trans (congrArg (pullbackPicardHom (fibreExtIso c π κ φ').hom) hx)))

end Fibre

section BasePoint

variable {k : Type u} [Field k] {U T : Scheme.{u}} {p : U ⟶ Spec (CommRingCat.of k)} {f : k[X]}
  (c : Chart p f) (π : T ⟶ U) (𝒥 : Over (Spec (CommRingCat.of (Localization.Away f)))) [GrpObj 𝒥]

theorem comp_assoc_aux {A κ L L' : Type u} [CommRing A] [CommRing κ] [CommRing L] [CommRing L']
    (κ₀ : A →+* κ) (ρ : L →+* L') (φ : κ →+* L) (φ' : κ →+* L') (h : ρ.comp φ = φ') :
    ρ.comp (φ.comp κ₀) = φ'.comp κ₀ := by rw [← RingHom.comp_assoc, h]

/-- A **base point datum** for `𝒥/Spec A'`: for a field point `κ₀ : A' → κ` (generic or closed point)
and a `CurveAJ` `G` of the fibre curve `T_{κ₀}`, a natural isomorphism `𝒥(φ ∘ κ₀) ≅ G.J(φ)` for
`φ : κ → L`. -/
structure BasePt {κ : Type u} [Field κ] (κ₀ : Localization.Away f →+* κ)
    (G : CurveAJ (baseFibreπ c π κ₀)) where
  e : ∀ {L : Type u} [Field L] (φ : κ →+* L), PtsAt 𝒥 (φ.comp κ₀) ≃* PtsAt G.J φ
  e_natural : ∀ {L L' : Type u} [Field L] [Field L'] (ρ : L →+* L') (φ : κ →+* L) (φ' : κ →+* L')
    (h : ρ.comp φ = φ') (w : PtsAt 𝒥 (φ.comp κ₀)),
    e φ' (PtsAt.map 𝒥 ρ (comp_assoc_aux κ₀ ρ φ φ' h) w) = PtsAt.map G.J ρ h (e φ w)

variable {c π 𝒥} {κ : Type u} [Field κ] {κ₀ : Localization.Away f →+* κ} {G : CurveAJ (baseFibreπ c π κ₀)}

/-- The Abel–Jacobi map at the point `φ ∘ κ₀` induced by a base point. -/
def BasePt.ajAt (B : BasePt c π 𝒥 κ₀ G) {L : Type u} [Field L] (φ : κ →+* L) (hφ : EssFT φ) :
    Multiplicative (picDegZero (baseFibreπ c π (φ.comp κ₀))) →* PtsAt 𝒥 (φ.comp κ₀) :=
  ((B.e φ).symm.toMonoidHom).comp ((G.aj φ hφ).comp (fibreAJEquiv c π κ₀ φ).toMonoidHom)

theorem BasePt.ajAt_injective (B : BasePt c π 𝒥 κ₀ G) {L : Type u} [Field L] (φ : κ →+* L)
    (hφ : EssFT φ) : Function.Injective (B.ajAt φ hφ) :=
  (B.e φ).symm.injective.comp ((G.aj_injective φ hφ).comp (fibreAJEquiv c π κ₀ φ).injective)

theorem BasePt.ajAt_surjective (B : BasePt c π 𝒥 κ₀ G) {L : Type u} [Field L] (φ : κ →+* L)
    (hφ : EssFT φ)
    (hp : ∃ σ : Spec (CommRingCat.of L) ⟶ baseFibre c π (φ.comp κ₀),
      σ ≫ baseFibreπ c π (φ.comp κ₀) = 𝟙 _) : Function.Surjective (B.ajAt φ hφ) := by
  obtain ⟨σ, hσ⟩ := hp
  refine (B.e φ).symm.surjective.comp ((G.aj_surjective φ hφ ⟨σ ≫ (fibreExtIso c π κ₀ φ).inv, ?_⟩).comp
    (fibreAJEquiv c π κ₀ φ).surjective)
  exact (abstract_pt (fibreExtIso c π κ₀ φ) σ _ (baseFibreπ c π (φ.comp κ₀))
    (fibreExtIso_hom_comp c π κ₀ φ)).trans hσ

theorem BasePt.ajAt_natural (B : BasePt c π 𝒥 κ₀ G) {L L' : Type u} [Field L] [Field L']
    (ρ : L →+* L') (φ : κ →+* L) (hφ : EssFT φ) (φ' : κ →+* L') (hφ' : EssFT φ')
    (h : ρ.comp φ = φ')
    (x : picDegZero (baseFibreπ c π (φ.comp κ₀))) (x' : picDegZero (baseFibreπ c π (φ'.comp κ₀)))
    (hx : pullbackPicardHom (baseFibreMap c π ρ (comp_assoc_aux κ₀ ρ φ φ' h))
      (x : (baseFibre c π (φ.comp κ₀)).picardGroup) = (x' : (baseFibre c π (φ'.comp κ₀)).picardGroup)) :
    B.ajAt φ' hφ' (Multiplicative.ofAdd x') =
      PtsAt.map 𝒥 ρ (comp_assoc_aux κ₀ ρ φ φ' h) (B.ajAt φ hφ (Multiplicative.ofAdd x)) := by
  have hnat := G.aj_natural φ hφ ρ φ' hφ' h (extNatMap c π κ₀ φ ρ φ' h)
    (extNatMap_π c π κ₀ φ ρ φ' h) (extNatMap_ι c π κ₀ φ ρ φ' h)
    (Multiplicative.toAdd (fibreAJEquiv c π κ₀ φ (Multiplicative.ofAdd x)))
    (Multiplicative.toAdd (fibreAJEquiv c π κ₀ φ' (Multiplicative.ofAdd x')))
    (fibreAJEquiv_natural c π κ₀ φ ρ φ' h x x' hx)
  simp only [ofAdd_toAdd] at hnat
  show (B.e φ').symm (G.aj φ' hφ' (fibreAJEquiv c π κ₀ φ' (Multiplicative.ofAdd x'))) =
    PtsAt.map 𝒥 ρ _ ((B.e φ).symm (G.aj φ hφ (fibreAJEquiv c π κ₀ φ (Multiplicative.ofAdd x))))
  rw [hnat, MulEquiv.symm_apply_eq, B.e_natural ρ φ φ' h, MulEquiv.apply_symm_apply]

/-- `ajAt` transported along an equality `φ ∘ κ₀ = ψ`. -/
def BasePt.ajFor (B : BasePt c π 𝒥 κ₀ G) {L : Type u} [Field L] (ψ : Localization.Away f →+* L)
    (φ : κ →+* L) (h : φ.comp κ₀ = ψ) (hφ : EssFT φ) :
    Multiplicative (picDegZero (baseFibreπ c π ψ)) →* PtsAt 𝒥 ψ := by
  subst h; exact B.ajAt φ hφ

theorem BasePt.ajFor_rfl (B : BasePt c π 𝒥 κ₀ G) {L : Type u} [Field L] (φ : κ →+* L)
    (hφ : EssFT φ) : B.ajFor (φ.comp κ₀) φ rfl hφ = B.ajAt φ hφ := rfl

theorem BasePt.ajFor_injective (B : BasePt c π 𝒥 κ₀ G) {L : Type u} [Field L]
    (ψ : Localization.Away f →+* L) (φ : κ →+* L) (h : φ.comp κ₀ = ψ) (hφ : EssFT φ) :
    Function.Injective (B.ajFor ψ φ h hφ) := by
  subst h; exact B.ajAt_injective φ hφ

theorem BasePt.ajFor_surjective (B : BasePt c π 𝒥 κ₀ G) {L : Type u} [Field L]
    (ψ : Localization.Away f →+* L) (φ : κ →+* L) (h : φ.comp κ₀ = ψ) (hφ : EssFT φ)
    (hp : ∃ σ : Spec (CommRingCat.of L) ⟶ baseFibre c π ψ, σ ≫ baseFibreπ c π ψ = 𝟙 _) :
    Function.Surjective (B.ajFor ψ φ h hφ) := by
  subst h; exact B.ajAt_surjective φ hφ hp

theorem BasePt.ajFor_id (B : BasePt c π 𝒥 κ₀ G) (hφ : EssFT (RingHom.id κ))
    (x : picDegZero (baseFibreπ c π κ₀)) :
    B.ajFor κ₀ (RingHom.id κ) (RingHom.id_comp κ₀) hφ (Multiplicative.ofAdd x) =
      B.ajAt (RingHom.id κ) hφ (Multiplicative.ofAdd x) := rfl

/-- The Abel–Jacobi point of `x` at the base point itself (`φ = id`). -/
def curveAJPt (G : CurveAJ (baseFibreπ c π κ₀)) (x : T.picardGroup)
    (hx : pullbackPicardHom (baseFibreι c π ((RingHom.id κ).comp κ₀)) x ∈
      picDegZero (baseFibreπ c π ((RingHom.id κ).comp κ₀))) : PtsAt G.J (RingHom.id κ) :=
  G.aj (RingHom.id κ) (essFT_of_surjective _ Function.surjective_id)
    (fibreAJEquiv c π κ₀ (RingHom.id κ) (Multiplicative.ofAdd ⟨_, hx⟩))

theorem BasePt.ajAt_id (B : BasePt c π 𝒥 κ₀ G) (x : T.picardGroup)
    (hx : pullbackPicardHom (baseFibreι c π ((RingHom.id κ).comp κ₀)) x ∈
      picDegZero (baseFibreπ c π ((RingHom.id κ).comp κ₀))) :
    B.ajAt (RingHom.id κ) (essFT_of_surjective _ Function.surjective_id)
      (Multiplicative.ofAdd ⟨_, hx⟩) = (B.e (RingHom.id κ)).symm (curveAJPt G x hx) := rfl

end BasePoint

end KLOS.Neron.Spec

end
