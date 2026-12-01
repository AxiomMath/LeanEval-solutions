module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.BaseChangeSections
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.E123BridgeAV
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.FibreYoneda
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.TraceSpreadYonedaProof
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.NeronIso
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.GenericFibre

set_option maxSynthPendingDepth 3

/-!
# Transport of a homomorphism of abelian varieties along an isomorphism of base fields

Given a field map `σ : K → K'`, an abelian variety `J'/K'` whose points are naturally identified with
those of `G/K` (`PtsAt J' χ ≃* PtsAt G (χ ∘ σ)`), and a homomorphism `φK : G → a^* Jc`, we produce a
homomorphism `φ' : J' → ψ^* Jc` (`ψ = σ ∘ a`) with the transported quasi-surjectivity on points.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  KLOS.Neron.Spec

universe u

attribute [local instance] CategoryTheory.Hom.group

namespace KLOS.Descent

section Transport

variable {K K' : Type u} [Field K] [Field K'] (σ : K →+* K')

/-- Postcomposition with a homomorphism, as a monoid hom on hom-groups into group objects. -/
def postcompMonoidHom {S : Scheme.{u}} {Z X Y : Over S} [GrpObj X] [GrpObj Y] (H : X ⟶ Y)
    [IsMonHom H] : (Z ⟶ X) →* (Z ⟶ Y) where
  toFun w := w ≫ H
  map_one' := by
    simp only [Hom.one_def]
    rw [Category.assoc, IsMonHom.one_hom]
  map_mul' a b := by
    simp only [Hom.mul_def, Category.assoc]
    rw [IsMonHom.mul_hom, ← Category.assoc, CartesianMonoidalCategory.lift_map]

/-- Weil's theorem, base-changed form. -/
theorem exists_iso_of_pts_baseChange (G : Over (Spec (CommRingCat.of K))) [GrpObj G]
    [IsAbelianVariety K G] (J' : Over (Spec (CommRingCat.of K'))) [GrpObj J']
    [IsAbelianVariety K' J']
    (θ : ∀ {L : Type u} [Field L] (χ : K' →+* L), PtsAt J' χ ≃* PtsAt G (χ.comp σ))
    (hθ : ∀ {L L' : Type u} [Field L] [Field L'] (ρ : L →+* L') (χ : K' →+* L) (χ' : K' →+* L')
      (h : ρ.comp χ = χ') (w : PtsAt J' χ),
      θ χ' (PtsAt.map J' ρ h w) = PtsAt.map G ρ (by rw [← RingHom.comp_assoc, h]) (θ χ w)) :
    ∃ Θ : J' ≅ baseChangeOver σ G, IsMonHom Θ.hom ∧
      ∀ {L : Type u} [Field L] (χ : K' →+* L) (w : PtsAt J' χ),
        ptsPullback σ G χ (w ≫ Θ.hom) = θ χ w := by
  haveI := E123.isAbelianVariety_baseChangeOver σ G
  obtain ⟨Θ, hΘ, h⟩ := weil_iso_of_pts J' (baseChangeOver σ G)
    (fun χ => (θ χ).trans (ptsPullback σ G χ).symm) (by
      intro L L' _ _ ρ χ χ' h w
      simp only [MulEquiv.trans_apply]
      rw [hθ ρ χ χ' h w, MulEquiv.symm_apply_eq, ptsPullback_map, MulEquiv.apply_symm_apply])
  refine ⟨Θ, hΘ, ?_⟩
  intro L _ χ w
  have := h χ w
  simp only [MulEquiv.trans_apply] at this
  rw [← this, MulEquiv.apply_symm_apply]

variable {A : Type u} [CommRing A]

/-- `(a^*Jc)(χ ∘ σ) ≃* ((σ ∘ a)^*Jc)(χ)`, both being `Jc(χ ∘ σ ∘ a)`. -/
def viaPts (Jc : Over (Spec (CommRingCat.of A))) [GrpObj Jc] (a : A →+* K) {R : Type u}
    [CommRing R] (χ : K' →+* R) :
    PtsAt (baseChangeOver a Jc) (χ.comp σ) ≃* PtsAt (baseChangeOver (σ.comp a) Jc) χ :=
  (ptsPullback a Jc (χ.comp σ)).trans
    ((ptsCongr Jc (by rw [RingHom.comp_assoc] : (χ.comp σ).comp a = χ.comp (σ.comp a))).trans
      (ptsPullback (σ.comp a) Jc χ).symm)

theorem viaPts_map (Jc : Over (Spec (CommRingCat.of A))) [GrpObj Jc] (a : A →+* K) {R R' : Type u}
    [CommRing R] [CommRing R'] (χ : K' →+* R) (χ' : K' →+* R') (ρ : R →+* R')
    (h : ρ.comp χ = χ') (y : PtsAt (baseChangeOver a Jc) (χ.comp σ)) :
    viaPts σ Jc a χ' (PtsAt.map _ ρ (by rw [← RingHom.comp_assoc, h]) y) =
      PtsAt.map _ ρ h (viaPts σ Jc a χ y) := by
  simp only [viaPts, MulEquiv.trans_apply]
  rw [MulEquiv.symm_apply_eq, ptsPullback_map, ptsCongr_apply, ptsCongr_apply, ptsPullback_map,
    MulEquiv.apply_symm_apply]
  simp only [ptsCongr_apply, PtsAt.map_map]
  exact PtsAt.map_congr Jc (by simp) _ _ _

theorem ptsAt_map_comp_hom {B : Type u} [CommRing B]
    (J₁ J₂ : Over (Spec (CommRingCat.of B))) [GrpObj J₁] [GrpObj J₂] (H : J₁ ⟶ J₂)
    {R R' : Type u} [CommRing R] [CommRing R'] {χ : B →+* R} {χ' : B →+* R'} (ρ : R →+* R')
    (h : ρ.comp χ = χ') (w : PtsAt J₁ χ) :
    PtsAt.map J₁ ρ h w ≫ H = PtsAt.map J₂ ρ h (w ≫ H) := by
  simp [PtsAt.map]

/-- **Transport of a homomorphism along an isomorphism of base fields** (`σ : K ≅ K'`). -/
theorem exists_hom_of_transport {A : Type u} [CommRing A] (Jc : Over (Spec (CommRingCat.of A)))
    [GrpObj Jc] (a : A →+* K) (ψ : A →+* K') (hψ : ψ = σ.comp a) (τ : K' →+* K)
    (hτ : τ.comp σ = RingHom.id K) (hτ' : σ.comp τ = RingHom.id K')
    (G : Over (Spec (CommRingCat.of K))) [GrpObj G] [IsAbelianVariety K G]
    (J' : Over (Spec (CommRingCat.of K'))) [GrpObj J'] [IsAbelianVariety K' J']
    (θ : ∀ {L : Type u} [Field L] (χ : K' →+* L), PtsAt J' χ ≃* PtsAt G (χ.comp σ))
    (hθ : ∀ {L L' : Type u} [Field L] [Field L'] (ρ : L →+* L') (χ : K' →+* L) (χ' : K' →+* L')
      (h : ρ.comp χ = χ') (w : PtsAt J' χ),
      θ χ' (PtsAt.map J' ρ h w) = PtsAt.map G ρ (by rw [← RingHom.comp_assoc, h]) (θ χ w))
    (φK : G ⟶ baseChangeOver a Jc) [IsMonHom φK] (m : ℕ)
    (hqs : ∀ y : PtsAt (baseChangeOver a Jc) (RingHom.id K),
      ∃ x : PtsAt G (RingHom.id K), x ≫ φK = y ^ m) :
    ∃ (φ' : J' ⟶ baseChangeOver ψ Jc) (_ : IsMonHom φ'),
      ∀ y : PtsAt (baseChangeOver ψ Jc) (RingHom.id K'),
        ∃ x : PtsAt J' (RingHom.id K'), x ≫ φ' = y ^ m := by
  subst hψ
  obtain ⟨Θ, hΘ, hΘpts⟩ := exists_iso_of_pts_baseChange σ G J' θ hθ
  let η : ∀ (R : Type u) [CommRing R] (χ : K' →+* R),
      PtsAt J' χ →* PtsAt (baseChangeOver (σ.comp a) Jc) χ := fun R _ χ =>
    (viaPts σ Jc a χ).toMonoidHom.comp ((postcompMonoidHom φK).comp
      ((ptsPullback σ G χ).toMonoidHom.comp (postcompMonoidHom Θ.hom)))
  have nat : ∀ {R R' : Type u} [CommRing R] [CommRing R'] (χ : K' →+* R) (χ' : K' →+* R')
      (ρ : R →+* R') (h : ρ.comp χ = χ') (x : PtsAt J' χ),
      η R' χ' (PtsAt.map J' ρ h x) = PtsAt.map _ ρ h (η R χ x) := by
    intro R R' _ _ χ χ' ρ h x
    simp only [η, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, postcompMonoidHom,
      MonoidHom.coe_mk, OneHom.coe_mk]
    rw [ptsAt_map_comp_hom _ _ Θ.hom, ptsPullback_map, ptsAt_map_comp_hom _ _ φK, viaPts_map]
  obtain ⟨φ', hφ'⟩ := exists_hom_of_pts_natTrans J' (baseChangeOver (σ.comp a) Jc)
    (fun R _ χ => η R χ) (fun χ χ' ρ h x => nat χ χ' ρ h x)
  have hmon : IsMonHom φ' :=
    isMonHom_of_pts φ' (fun R _ χ => η R χ) hφ' (fun R _ χ => map_one (η R χ))
      (fun R _ χ x y => map_mul (η R χ) x y)
  refine ⟨φ', hmon, fun y => ?_⟩
  have h1 : τ.comp ((RingHom.id K').comp (σ.comp a)) = (RingHom.id K).comp a := by
    rw [RingHom.id_comp, RingHom.id_comp, ← RingHom.comp_assoc, hτ, RingHom.id_comp]
  have h2 : σ.comp (RingHom.id K) = (RingHom.id K').comp σ := rfl
  let y1 := ptsPullback (σ.comp a) Jc (RingHom.id K') y
  let yK := (ptsPullback a Jc (RingHom.id K)).symm (PtsAt.map Jc τ h1 y1)
  obtain ⟨xK, hxK⟩ := hqs yK
  refine ⟨(θ (RingHom.id K')).symm (PtsAt.map G σ h2 xK), ?_⟩
  have key : viaPts σ Jc a (RingHom.id K') (PtsAt.map _ σ h2 yK) = y := by
    simp only [viaPts, MulEquiv.trans_apply]
    rw [MulEquiv.symm_apply_eq, ptsPullback_map, ptsCongr_apply]
    simp only [yK, MulEquiv.apply_symm_apply]
    rw [PtsAt.map_map, PtsAt.map_map,
      PtsAt.map_congr Jc (show ((RingHom.id K').comp σ).comp τ = RingHom.id K' by
        rw [RingHom.id_comp, hτ']) _ (RingHom.id_comp _), PtsAt.map_id]
  rw [hφ']
  simp only [η, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, postcompMonoidHom,
    MonoidHom.coe_mk, OneHom.coe_mk]
  rw [hΘpts, MulEquiv.apply_symm_apply, ptsAt_map_comp_hom _ _ φK, hxK, map_pow, map_pow, key]

/-- An open immersion `Spec S ↪ Spec R` of integral affine schemes induces an isomorphism of
fraction fields (compatible with `g`). -/
theorem exists_fractionRing_equiv_of_isOpenImmersion {R S : Type u} [CommRing R] [IsDomain R]
    [CommRing S] [IsDomain S] (g : R →+* S)
    [IsOpenImmersion (Spec.map (CommRingCat.ofHom g))] :
    ∃ e : FractionRing R ≃+* FractionRing S,
      e.toRingHom.comp (algebraMap R (FractionRing R)) = (algebraMap S (FractionRing S)).comp g := by
  obtain ⟨eS, hS, hSc⟩ := KLOS.Neron.Spec.GenericFibre.exists_iso_spec_stalk (U := Spec (CommRingCat.of R)) (CommRingCat.of S)
    (Spec.map (CommRingCat.ofHom g))
  obtain ⟨eR, hR, hRc⟩ := KLOS.Neron.Spec.GenericFibre.exists_iso_spec_stalk (U := Spec (CommRingCat.of R)) (CommRingCat.of R)
    (𝟙 _)
  haveI : Mono ((Spec (CommRingCat.of R)).fromSpecStalk (genericPoint (Spec (CommRingCat.of R)))) :=
    inferInstance
  let u : Spec (CommRingCat.of (FractionRing S)) ⟶ Spec (CommRingCat.of (FractionRing R)) :=
    eS ≫ inv eR
  haveI : IsIso u := inferInstance
  have hRc' : Spec.map (CommRingCat.ofHom (algebraMap R (FractionRing R))) =
      eR ≫ (Spec (CommRingCat.of R)).fromSpecStalk
        (genericPoint (Spec (CommRingCat.of R))) := by
    simpa using hRc.symm
  have hu : u ≫ Spec.map (CommRingCat.ofHom (algebraMap R (FractionRing R))) =
      Spec.map (CommRingCat.ofHom (algebraMap S (FractionRing S))) ≫
        Spec.map (CommRingCat.ofHom g) := by
    rw [hRc', ← hSc]
    simp [u]
  let σ' : CommRingCat.of (FractionRing R) ⟶ CommRingCat.of (FractionRing S) := Spec.preimage u
  have hσ' : Spec.map σ' = u := Spec.map_preimage u
  let ρ' : CommRingCat.of (FractionRing S) ⟶ CommRingCat.of (FractionRing R) :=
    Spec.preimage (inv u)
  have hρ' : Spec.map ρ' = inv u := Spec.map_preimage _
  let iso : CommRingCat.of (FractionRing R) ≅ CommRingCat.of (FractionRing S) :=
    { hom := σ', inv := ρ'
      hom_inv_id := Spec.map_injective (by rw [Spec.map_comp, hσ', hρ']; simp)
      inv_hom_id := Spec.map_injective (by rw [Spec.map_comp, hσ', hρ']; simp) }
  have hbij : Function.Bijective σ'.hom := iso.commRingCatIsoToRingEquiv.bijective
  refine ⟨RingEquiv.ofBijective σ'.hom hbij, ?_⟩
  have : Spec.map (CommRingCat.ofHom (algebraMap R (FractionRing R)) ≫ σ') =
      Spec.map (CommRingCat.ofHom g ≫ CommRingCat.ofHom (algebraMap S (FractionRing S))) := by
    rw [Spec.map_comp, Spec.map_comp, hσ', hu]
  have := congrArg CommRingCat.Hom.hom (Spec.map_injective this)
  exact this

end Transport

end KLOS.Descent

end
