module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.LangNeronCurveSections
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.LangNeronCurveGenericTransport
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.GDefs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.NeronExtend
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.FibreYoneda
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.E123Extend
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.LangNeronCurveSpreadMonHom

set_option maxSynthPendingDepth 3

/-!
# Spreading a homomorphism out of the generic fibre, with sections-level quasi-surjectivity

Interface for `KLOS.Descent.exists_spread_homs`.  Notation: `B` a domain, `K = Frac B`, `s ≠ 0`,
`B_s = Localization.Away s`, `ι : B → B_s`, `κ : B_s → K` (`awayToFrac`), `κ ∘ ι = algebraMap B K`.

* `ptsBC`: the identification `X_s(θ ∘ κ) ≃* X_K(θ)` of points of base changes (both are
  `X(θ ∘ κ ∘ ι)`), natural in `θ`.
* `exists_spread_core`: a hom `φK : X_K ⟶ Y_K` is the generic fibre (on all `K`-algebra points,
  `ptsBC`) of a hom `φ : X_s ⟶ Y_s`.
* `quasiSurj_sections_of_rel`: quasi-surjectivity of `φ` on sections over `B_s` from the points-level
  quasi-surjectivity of `φK`, using `E123.sections_bijective_of_dim_le_one`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  KLOS.Neron KLOS.Neron.Spec

universe u

namespace KLOS.Descent

section PtsBC

variable {A B C D R : Type u} [CommRing A] [CommRing B] [CommRing C] [CommRing D] [CommRing R]

/-- `(u^*Y)(θ ∘ v) ≃* (w^*Y)(θ)` for `v ∘ u = w`: both are `Y(θ ∘ v ∘ u)`. -/
def ptsBC (Y : Over (Spec (CommRingCat.of A))) [GrpObj Y] (u : A →+* C) (v : C →+* D)
    (w : A →+* D) (h : v.comp u = w) (θ : D →+* R) :
    PtsAt (baseChangeOver u Y) (θ.comp v) ≃* PtsAt (baseChangeOver w Y) θ :=
  (ptsPullback u Y (θ.comp v)).trans
    ((ptsCongr Y (by rw [RingHom.comp_assoc, h])).trans (ptsPullback w Y θ).symm)

theorem ptsPullback_left (Y : Over (Spec (CommRingCat.of A))) [GrpObj Y] (u : A →+* C)
    (ψ : C →+* R) (z : PtsAt (baseChangeOver u Y) ψ) :
    (ptsPullback u Y ψ z).left = z.left ≫ pullback.fst Y.hom (Spec.map (CommRingCat.ofHom u)) := by
  simp only [ptsPullback, pullbackHomEquiv, precompIsoEquiv, MulEquiv.trans_apply,
    MulEquiv.coe_mk, Equiv.coe_fn_mk]
  rw [Over.comp_left]
  simp
  exact KLOS.MordellWeil.Weak.Spreading.pbPts_left _ _

theorem ptsCongr_left (Y : Over (Spec (CommRingCat.of A))) [GrpObj Y] {ψ ψ' : A →+* R}
    (h : ψ = ψ') (x : PtsAt Y ψ) : (ptsCongr Y h x).left = x.left := by
  subst h; rfl

theorem ptsAt_ext_fst (Y : Over (Spec (CommRingCat.of A))) [GrpObj Y] (u : A →+* C)
    (ψ : C →+* R) (z z' : PtsAt (baseChangeOver u Y) ψ)
    (h : z.left ≫ pullback.fst Y.hom (Spec.map (CommRingCat.ofHom u)) =
      z'.left ≫ pullback.fst Y.hom (Spec.map (CommRingCat.ofHom u))) : z = z' :=
  (ptsPullback u Y ψ).injective
    (Over.OverMorphism.ext (by rw [ptsPullback_left, ptsPullback_left]; exact h))

theorem ptsBC_left (Y : Over (Spec (CommRingCat.of A))) [GrpObj Y] (u : A →+* C) (v : C →+* D)
    (w : A →+* D) (h : v.comp u = w) (θ : D →+* R) (z : PtsAt (baseChangeOver u Y) (θ.comp v)) :
    (ptsBC Y u v w h θ z).left ≫ pullback.fst Y.hom (Spec.map (CommRingCat.ofHom w)) =
      z.left ≫ pullback.fst Y.hom (Spec.map (CommRingCat.ofHom u)) := by
  have h1 : ptsPullback w Y θ (ptsBC Y u v w h θ z) =
      ptsCongr Y (by rw [RingHom.comp_assoc, h]) (ptsPullback u Y (θ.comp v) z) := by
    simp only [ptsBC, MulEquiv.trans_apply, MulEquiv.apply_symm_apply]
  have h2 := congrArg Over.Hom.left h1
  rw [ptsPullback_left, ptsCongr_left, ptsPullback_left] at h2
  exact h2

end PtsBC

section PtsComp

variable {A B C R R' : Type u} [CommRing A] [CommRing B] [CommRing C] [CommRing R] [CommRing R']

/-- `(σ^* a^* Y)(θ) ≃* ((σ ∘ a)^* Y)(θ)`: both are `Y(θ ∘ σ ∘ a)`. -/
def ptsComp (Y : Over (Spec (CommRingCat.of A))) [GrpObj Y] (a : A →+* B) (σ : B →+* C)
    (θ : C →+* R) :
    PtsAt (baseChangeOver σ (baseChangeOver a Y)) θ ≃* PtsAt (baseChangeOver (σ.comp a) Y) θ :=
  (ptsPullback σ (baseChangeOver a Y) θ).trans ((ptsPullback a Y (θ.comp σ)).trans
    ((ptsCongr Y (by rw [RingHom.comp_assoc])).trans (ptsPullback (σ.comp a) Y θ).symm))

theorem ptsComp_left (Y : Over (Spec (CommRingCat.of A))) [GrpObj Y] (a : A →+* B) (σ : B →+* C)
    (θ : C →+* R) (z : PtsAt (baseChangeOver σ (baseChangeOver a Y)) θ) :
    (ptsComp Y a σ θ z).left ≫ pullback.fst Y.hom (Spec.map (CommRingCat.ofHom (σ.comp a))) =
      (z.left ≫ pullback.fst (baseChangeOver a Y).hom (Spec.map (CommRingCat.ofHom σ))) ≫
        pullback.fst Y.hom (Spec.map (CommRingCat.ofHom a)) := by
  have h1 : ptsPullback (σ.comp a) Y θ (ptsComp Y a σ θ z) =
      ptsCongr Y (by rw [RingHom.comp_assoc]) (ptsPullback a Y (θ.comp σ)
        (ptsPullback σ (baseChangeOver a Y) θ z)) := by
    simp only [ptsComp, MulEquiv.trans_apply, MulEquiv.apply_symm_apply]
  have h2 := congrArg Over.Hom.left h1
  rw [ptsPullback_left, ptsCongr_left, ptsPullback_left, ptsPullback_left] at h2
  exact h2

theorem ptsAt_map_left {Q : Type u} [CommRing Q] (J : Over (Spec (CommRingCat.of Q))) [GrpObj J]
    {θ : Q →+* R} {θ' : Q →+* R'} (ρ : R →+* R') (h : ρ.comp θ = θ') (x : PtsAt J θ) :
    (PtsAt.map J ρ h x).left = Spec.map (CommRingCat.ofHom ρ) ≫ x.left := rfl

theorem ptsComp_map (Y : Over (Spec (CommRingCat.of A))) [GrpObj Y] (a : A →+* B) (σ : B →+* C)
    (θ : C →+* R) (θ' : C →+* R') (ρ : R →+* R') (h : ρ.comp θ = θ')
    (z : PtsAt (baseChangeOver σ (baseChangeOver a Y)) θ) :
    ptsComp Y a σ θ' (PtsAt.map _ ρ h z) = PtsAt.map _ ρ h (ptsComp Y a σ θ z) := by
  apply ptsAt_ext_fst
  rw [ptsComp_left, ptsAt_map_left, ptsAt_map_left]
  simp only [Category.assoc]
  rw [ptsComp_left]
  simp only [Category.assoc]

end PtsComp

/-- Yoneda: a natural family of group isomorphisms of points transports a homomorphism. -/
theorem exists_hom_of_ptsEquiv {Q : Type u} [CommRing Q] (T U V : Over (Spec (CommRingCat.of Q)))
    [GrpObj T] [GrpObj U] [GrpObj V]
    (e : ∀ (R : Type u) [CommRing R] (θ : Q →+* R), PtsAt U θ ≃* PtsAt V θ)
    (nat : ∀ {R R' : Type u} [CommRing R] [CommRing R'] (θ : Q →+* R) (θ' : Q →+* R')
      (ρ : R →+* R') (h : ρ.comp θ = θ') (x : PtsAt U θ),
      e R' θ' (PtsAt.map U ρ h x) = PtsAt.map V ρ h (e R θ x)) (g : T ⟶ U) :
    ∃ g' : T ⟶ V, ∀ (R : Type u) [CommRing R] (θ : Q →+* R) (w : PtsAt T θ),
      w ≫ g' = e R θ (w ≫ g) := by
  refine exists_hom_of_pts_natTrans T V (fun R _ θ w => e R θ (w ≫ g)) ?_
  intro R R' _ _ θ θ' ρ h w
  rw [ptsAt_map_comp_hom _ _ g, nat]

/-- The canonical map `B_s → Frac B`. -/
def awayToFrac {B : Type u} [CommRing B] [IsDomain B] (s : B) (hs : s ≠ 0) :
    Localization.Away s →+* FractionRing B :=
  IsLocalization.Away.lift s (isUnit_iff_ne_zero.2
    ((map_ne_zero_iff _ (IsFractionRing.injective B (FractionRing B))).2 hs))

theorem awayToFrac_comp {B : Type u} [CommRing B] [IsDomain B] (s : B) (hs : s ≠ 0) :
    (awayToFrac s hs).comp (algebraMap B (Localization.Away s)) = algebraMap B (FractionRing B) :=
  IsLocalization.Away.lift_comp s _

theorem ptsBC_ptsComp {A B C D R : Type u} [CommRing A] [CommRing B] [CommRing C] [CommRing D]
    [CommRing R] (Y : Over (Spec (CommRingCat.of A))) [GrpObj Y] (a : A →+* B) (u : B →+* C)
    (v : C →+* D) (w : B →+* D) (h : v.comp u = w) (h' : v.comp (u.comp a) = w.comp a)
    (θ : D →+* R) (y : PtsAt (baseChangeOver u (baseChangeOver a Y)) (θ.comp v)) :
    ptsBC Y (u.comp a) v (w.comp a) h' θ (ptsComp Y a u (θ.comp v) y) =
      ptsComp Y a w θ (ptsBC (baseChangeOver a Y) u v w h θ y) := by
  apply ptsAt_ext_fst
  rw [ptsBC_left, ptsComp_left, ptsComp_left, ptsBC_left]

open KLOS.MordellWeil.Weak.Spreading in
/-- **Spreading out (points form).**  A homomorphism-or-not `f : X_K ⟶ P_K` of abelian schemes over
a Dedekind domain `B` is, over some `B_s`, the generic fibre of `F : X_s ⟶ P_s`
(`NeronExtend.exists_partialExt_spread`), the compatibility being on all `K`-algebra points. -/
theorem exists_spread_pre {B : Type u} [CommRing B] [IsDomain B] [IsDedekindDomain B]
    (X P : Over (Spec (CommRingCat.of B))) [GrpObj X] [GrpObj P] [IsCommMonObj X] [IsCommMonObj P]
    [IsAbelianScheme X] [IsAbelianScheme P]
    (f : baseChangeOver (algebraMap B (FractionRing B)) X ⟶
      baseChangeOver (algebraMap B (FractionRing B)) P) :
    ∃ (s : B) (hs : s ≠ 0) (F : baseChangeOver (algebraMap B (Localization.Away s)) X ⟶
        baseChangeOver (algebraMap B (Localization.Away s)) P),
      ∀ (R : Type u) [CommRing R] (θ : FractionRing B →+* R)
        (z : PtsAt (baseChangeOver (algebraMap B (Localization.Away s)) X)
          (θ.comp (awayToFrac s hs))),
        ptsBC P (algebraMap B (Localization.Away s)) (awayToFrac s hs)
            (algebraMap B (FractionRing B)) (awayToFrac_comp s hs) θ (z ≫ F) =
          ptsBC X (algebraMap B (Localization.Away s)) (awayToFrac s hs)
            (algebraMap B (FractionRing B)) (awayToFrac_comp s hs) θ z ≫ f := by
  obtain ⟨s, hs, E, hU⟩ := KLOS.Neron.Spec.exists_partialExt_spread (𝒥 := X) (P := P) f
  refine ⟨s, hs, ?_⟩
  let ιA : Spec (CommRingCat.of (Localization.Away s)) ⟶ Spec (CommRingCat.of B) :=
    Spec.map (CommRingCat.ofHom (algebraMap B (Localization.Away s)))
  haveI : IsOpenImmersion ιA := IsOpenImmersion.of_isLocalization s
  have hrange : Set.range (pullback.fst X.hom ιA) ⊆ (E.U : Set X.left) := by
    rintro _ ⟨y, rfl⟩
    apply hU
    let W : (Spec (CommRingCat.of B)).Opens := PrimeSpectrum.basicOpen s
    have hrange2 : Set.range ιA = (W : Set (Spec (CommRingCat.of B))) :=
      PrimeSpectrum.localization_away_comap_range (Localization.Away s) s
    have hcond : X.hom ((pullback.fst X.hom ιA).base y) = ιA ((pullback.snd X.hom ιA).base y) := by
      have := congrArg (fun q => q.base y) (pullback.condition (f := X.hom) (g := ιA))
      simpa using this
    show X.hom ((pullback.fst X.hom ιA).base y) ∈ (W : Set (Spec (CommRingCat.of B)))
    rw [hcond, ← hrange2]
    exact ⟨_, rfl⟩
  let liftU : pullback X.hom ιA ⟶ (E.U : Scheme) :=
    IsOpenImmersion.lift E.U.ι (pullback.fst X.hom ιA) (by rw [Scheme.Opens.range_ι]; exact hrange)
  have hliftU : liftU ≫ E.U.ι = pullback.fst X.hom ιA := IsOpenImmersion.lift_fac _ _ _
  let F : baseChangeOver (algebraMap B (Localization.Away s)) X ⟶
      baseChangeOver (algebraMap B (Localization.Away s)) P :=
    Over.homMk (pullback.lift (liftU ≫ E.map) (pullback.snd X.hom ιA) (by
      rw [Category.assoc, E.comm, ← Category.assoc, hliftU]
      exact pullback.condition)) (pullback.lift_snd _ _ _)
  refine ⟨F, fun R _ θ z => ?_⟩
  apply ptsAt_ext_fst
  rw [ptsBC_left]
  have hF : F.left ≫ pullback.fst P.hom ιA = liftU ≫ E.map := pullback.lift_fst _ _ _
  have e1 : (z ≫ F).left ≫ pullback.fst P.hom ιA = z.left ≫ liftU ≫ E.map := by
    rw [Over.comp_left, Category.assoc, hF]
  let liftK := IsOpenImmersion.lift E.U.ι (pullback.fst X.hom (specAlg B (FractionRing B)))
    (by rw [Scheme.Opens.range_ι]; exact E.gen)
  have hliftK : liftK ≫ E.U.ι = pullback.fst X.hom (specAlg B (FractionRing B)) :=
    IsOpenImmersion.lift_fac _ _ _
  let w0 : Spec (CommRingCat.of R) ⟶ pullback X.hom (specAlg B (FractionRing B)) :=
    (ptsBC X (algebraMap B (Localization.Away s)) (awayToFrac s hs)
      (algebraMap B (FractionRing B)) (awayToFrac_comp s hs) θ z).left
  let z0 : Spec (CommRingCat.of R) ⟶ pullback X.hom ιA := z.left
  have key : w0 ≫ pullback.fst X.hom (specAlg B (FractionRing B)) = z0 ≫ pullback.fst X.hom ιA :=
    ptsBC_left X (algebraMap B (Localization.Away s)) (awayToFrac s hs)
      (algebraMap B (FractionRing B)) (awayToFrac_comp s hs) θ z
  have h3 : w0 ≫ liftK = z0 ≫ liftU := by
    rw [← cancel_mono E.U.ι, Category.assoc, Category.assoc, hliftK, hliftU]
    exact key
  have e2 : (ptsBC X (algebraMap B (Localization.Away s)) (awayToFrac s hs)
      (algebraMap B (FractionRing B)) (awayToFrac_comp s hs) θ z ≫ f).left ≫
        pullback.fst P.hom (specAlg B (FractionRing B)) = w0 ≫ liftK ≫ E.map :=
    (Category.assoc w0 f.left (pullback.fst P.hom (specAlg B (FractionRing B)))).trans
      (congrArg (fun q => w0 ≫ q) E.compat)
  refine e1.trans (Eq.trans ?_ e2.symm)
  calc z0 ≫ liftU ≫ E.map = (z0 ≫ liftU) ≫ E.map := (Category.assoc _ _ _).symm
    _ = (w0 ≫ liftK) ≫ E.map := by rw [h3]
    _ = w0 ≫ liftK ≫ E.map := Category.assoc _ _ _


/-- **Spreading out a morphism of abelian schemes from the generic fibre** (EGA IV 8.8.2, via
`NeronExtend.exists_partialExt_spread`).  The morphism `φ` over `B_s` satisfies `φ|_K = φK` on all
`K`-algebra points (`ptsBC`). -/
theorem exists_spread_core {A B : Type u} [CommRing A] [CommRing B] [IsDomain B]
    [IsNoetherianRing B] [IsIntegrallyClosed B] [Ring.KrullDimLE 1 B] (a : A →+* B)
    (X : Over (Spec (CommRingCat.of B))) [GrpObj X] [IsCommMonObj X] [IsAbelianScheme X]
    (Y : Over (Spec (CommRingCat.of A))) [GrpObj Y] [IsCommMonObj Y] [IsAbelianScheme Y]
    (φK : baseChangeOver (algebraMap B (FractionRing B)) X ⟶
      baseChangeOver ((algebraMap B (FractionRing B)).comp a) Y) :
    ∃ (s : B) (hs : s ≠ 0)
      (φ : baseChangeOver (algebraMap B (Localization.Away s)) X ⟶
        baseChangeOver ((algebraMap B (Localization.Away s)).comp a) Y),
      ∀ (R : Type u) [CommRing R] (θ : FractionRing B →+* R)
        (z : PtsAt (baseChangeOver (algebraMap B (Localization.Away s)) X)
          (θ.comp (awayToFrac s hs))),
        ptsBC Y ((algebraMap B (Localization.Away s)).comp a) (awayToFrac s hs)
            ((algebraMap B (FractionRing B)).comp a)
            (by rw [← RingHom.comp_assoc, awayToFrac_comp]) θ (z ≫ φ) =
          ptsBC X (algebraMap B (Localization.Away s)) (awayToFrac s hs)
            (algebraMap B (FractionRing B)) (awayToFrac_comp s hs) θ z ≫ φK := by
  haveI := E123.isDedekindDomain_of_krullDimLE_one (A := B)
  letI : IsCommMonObj (baseChangeOver a Y) :=
    KLOS.Descent.pullback_isCommMonObj (Spec.map (CommRingCat.ofHom a)) Y
  haveI : IsAbelianScheme (baseChangeOver a Y) :=
    KLOS.Descent.isAbelianScheme_pullback (Spec.map (CommRingCat.ofHom a)) Y
  obtain ⟨f, hf⟩ := exists_hom_of_ptsEquiv (baseChangeOver (algebraMap B (FractionRing B)) X)
    (baseChangeOver ((algebraMap B (FractionRing B)).comp a) Y)
    (baseChangeOver (algebraMap B (FractionRing B)) (baseChangeOver a Y))
    (fun R _ θ => (ptsComp Y a (algebraMap B (FractionRing B)) θ).symm)
    (by
      intro R R' _ _ θ θ' ρ h x
      rw [MulEquiv.symm_apply_eq, ptsComp_map, MulEquiv.apply_symm_apply]) φK
  obtain ⟨s, hs, F, hF⟩ := exists_spread_pre X (baseChangeOver a Y) f
  obtain ⟨φ, hφ⟩ := exists_hom_of_ptsEquiv (baseChangeOver (algebraMap B (Localization.Away s)) X)
    (baseChangeOver (algebraMap B (Localization.Away s)) (baseChangeOver a Y))
    (baseChangeOver ((algebraMap B (Localization.Away s)).comp a) Y)
    (fun R _ θ => ptsComp Y a (algebraMap B (Localization.Away s)) θ)
    (fun θ θ' ρ h x => ptsComp_map Y a _ θ θ' ρ h x) F
  refine ⟨s, hs, φ, fun R _ θ z => ?_⟩
  rw [hφ, ptsBC_ptsComp Y a _ _ _ (awayToFrac_comp s hs)
    (by rw [← RingHom.comp_assoc, awayToFrac_comp]), hF, ← MulEquiv.eq_symm_apply (ptsComp Y a _ θ), ← hf]

/-- **Quasi-surjectivity on sections over `B_s` from quasi-surjectivity on `K`-points.** -/
theorem exists_spread_homs_of_core {A B : Type u} [CommRing A] [CommRing B] [IsDomain B]
    [IsNoetherianRing B] [IsIntegrallyClosed B] [Ring.KrullDimLE 1 B] (a : A →+* B)
    (X : Over (Spec (CommRingCat.of B))) [GrpObj X] [IsCommMonObj X] [IsAbelianScheme X]
    (Y : Over (Spec (CommRingCat.of A))) [GrpObj Y] [IsCommMonObj Y] [IsAbelianScheme Y]
    (φK : baseChangeOver (algebraMap B (FractionRing B)) X ⟶
      baseChangeOver ((algebraMap B (FractionRing B)).comp a) Y) [IsMonHom φK] (m : ℕ)
    (hqsK : ∀ y : PtsAt (baseChangeOver ((algebraMap B (FractionRing B)).comp a) Y)
        (RingHom.id (FractionRing B)),
      ∃ x : PtsAt (baseChangeOver (algebraMap B (FractionRing B)) X) (RingHom.id (FractionRing B)),
        x ≫ φK = y ^ m) :
    ∃ (s : B) (_ : s ≠ 0) (φ : baseChangeOver (algebraMap B (Localization.Away s)) X ⟶
        baseChangeOver ((algebraMap B (Localization.Away s)).comp a) Y) (_ : IsMonHom φ),
      ∀ y : Sections (baseChangeOver ((algebraMap B (Localization.Away s)).comp a) Y),
        ∃ x : Sections (baseChangeOver (algebraMap B (Localization.Away s)) X), x ≫ φ = y ^ m := by
  obtain ⟨s, hs, φ, hrel⟩ := exists_spread_core a X Y φK
  have hsn : Submonoid.powers s ≤ nonZeroDivisors B := powers_le_nonZeroDivisors_of_noZeroDivisors hs
  letI : Algebra (Localization.Away s) (FractionRing B) := (awayToFrac s hs).toAlgebra
  haveI : IsScalarTower B (Localization.Away s) (FractionRing B) :=
    IsScalarTower.of_algebraMap_eq fun x => (RingHom.congr_fun (awayToFrac_comp s hs) x).symm
  haveI : IsDomain (Localization.Away s) := IsLocalization.isDomain_localization hsn
  haveI : IsNoetherianRing (Localization.Away s) :=
    IsLocalization.isNoetherianRing (Submonoid.powers s) _ inferInstance
  haveI : IsIntegrallyClosed (Localization.Away s) :=
    isIntegrallyClosed_of_isLocalization (Localization.Away s) (Submonoid.powers s) hsn
  haveI : Ring.KrullDimLE 1 (Localization.Away s) :=
    Ring.KrullDimLE.of_localization (Submonoid.powers s)
  haveI : IsFractionRing (Localization.Away s) (FractionRing B) :=
    IsFractionRing.isFractionRing_of_isLocalization (Submonoid.powers s) _ _ hsn
  letI : IsCommMonObj (baseChangeOver (algebraMap B (Localization.Away s)) X) :=
    KLOS.Descent.pullback_isCommMonObj (Spec.map (CommRingCat.ofHom (algebraMap B (Localization.Away s)))) X
  haveI : IsAbelianScheme (baseChangeOver (algebraMap B (Localization.Away s)) X) :=
    KLOS.Descent.isAbelianScheme_pullback (Spec.map (CommRingCat.ofHom (algebraMap B (Localization.Away s)))) X
  letI : IsCommMonObj (baseChangeOver ((algebraMap B (Localization.Away s)).comp a) Y) :=
    KLOS.Descent.pullback_isCommMonObj
      (Spec.map (CommRingCat.ofHom ((algebraMap B (Localization.Away s)).comp a))) Y
  haveI : IsAbelianScheme (baseChangeOver ((algebraMap B (Localization.Away s)).comp a) Y) :=
    KLOS.Descent.isAbelianScheme_pullback
      (Spec.map (CommRingCat.ofHom ((algebraMap B (Localization.Away s)).comp a))) Y
  have hcY : (awayToFrac s hs).comp ((algebraMap B (Localization.Away s)).comp a) =
      (algebraMap B (FractionRing B)).comp a := by
    rw [← RingHom.comp_assoc, awayToFrac_comp]
  have hmon : IsMonHom φ := by
    refine isMonHom_of_generic_pts (A' := Localization.Away s) (K' := FractionRing B) _ _ φ
      (fun R _ θ x y => ?_) (fun R _ θ => ?_)
    · apply (ptsBC Y ((algebraMap B (Localization.Away s)).comp a) (awayToFrac s hs)
        ((algebraMap B (FractionRing B)).comp a) hcY θ).injective
      rw [hrel _ θ (x * y), map_mul, map_mul, hrel _ θ x, hrel _ θ y]
      exact MonObj.mul_comp _ _ φK
    · apply (ptsBC Y ((algebraMap B (Localization.Away s)).comp a) (awayToFrac s hs)
        ((algebraMap B (FractionRing B)).comp a) hcY θ).injective
      rw [hrel _ θ 1, map_one, map_one]
      exact MonObj.one_comp φK
  refine ⟨s, hs, φ, hmon, ?_⟩
  have hX := E123.sections_bijective_of_dim_le_one (Localization.Away s) (FractionRing B)
    (baseChangeOver (algebraMap B (Localization.Away s)) X)
  have hY := E123.sections_bijective_of_dim_le_one (Localization.Away s) (FractionRing B)
    (baseChangeOver ((algebraMap B (Localization.Away s)).comp a) Y)
  intro y
  let eY := ptsBC Y ((algebraMap B (Localization.Away s)).comp a) (awayToFrac s hs)
    ((algebraMap B (FractionRing B)).comp a) hcY (RingHom.id (FractionRing B))
  let eX := ptsBC X (algebraMap B (Localization.Away s)) (awayToFrac s hs)
    (algebraMap B (FractionRing B)) (awayToFrac_comp s hs) (RingHom.id (FractionRing B))
  obtain ⟨xh, hxh⟩ := hqsK (eY (PtsAt.ofSection _ (algebraMap (Localization.Away s) (FractionRing B)) y))
  obtain ⟨x, hx⟩ := hX.2 (eX.symm xh)
  refine ⟨x, hY.1 (eY.injective ?_)⟩
  have h1 : PtsAt.ofSection (baseChangeOver ((algebraMap B (Localization.Away s)).comp a) Y)
      (algebraMap (Localization.Away s) (FractionRing B)) (x ≫ φ) =
      PtsAt.ofSection (baseChangeOver (algebraMap B (Localization.Away s)) X)
        (algebraMap (Localization.Away s) (FractionRing B)) x ≫ φ := by
    simp [PtsAt.ofSection]
  rw [h1, hx, map_pow, map_pow]
  have := hrel (FractionRing B) (RingHom.id _) (eX.symm xh)
  rw [← hxh]
  refine this.trans ?_
  simp [eX]

end KLOS.Descent

end
