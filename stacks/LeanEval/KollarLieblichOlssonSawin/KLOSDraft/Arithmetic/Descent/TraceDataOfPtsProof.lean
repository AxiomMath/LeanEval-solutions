module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.NTDTrace
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.BaseChangeSections
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.FibreYoneda
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.TraceSpreadPair
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.BaseChangeRing
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.BaseChangeAbelian

set_option maxSynthPendingDepth 3

/-!
# D-iii proof: `PtsPairData` over a finite `k₁` gives a `TraceData`

`𝒜 := B₁ ×_{k₁} Spec A₁` and `𝒥 := J''_{A₁}` are `baseChangeOver`s along `ιk`, `ιA`; the equivalences
`eA`, `eJ` come from `ptsPullback` and `ptsCongr`; `τsch` is the morphism produced by Yoneda
(`exists_hom_of_pts_natTrans`) from the natural transformation induced by `P₁.τ`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  Polynomial KLOS.Neron.Spec
open scoped CategoryTheory.MonObj
open CartesianMonoidalCategory

universe u

namespace KLOS.Descent.TD

section General

variable {A A' : Type u} [CommRing A] [CommRing A'] (i : A →+* A')
  (J : Over (Spec (CommRingCat.of A))) [GrpObj J]

/-- `J_{A'}(ψ) ≃* J(θ)` whenever `ψ ∘ ι = θ`. -/
def bcEquiv {R : Type u} [CommRing R] (ψ : A' →+* R) (θ : A →+* R) (h : ψ.comp i = θ) :
    PtsAt (baseChangeOver i J) ψ ≃* PtsAt J θ :=
  (ptsPullback i J ψ).trans (ptsCongr J h)

/-- naturality of `bcEquiv`. -/
theorem bcEquiv_nat {R R' : Type u} [CommRing R] [CommRing R'] (ψ : A' →+* R) (θ : A →+* R)
    (h : ψ.comp i = θ) (ρ : R →+* R') (ψ' : A' →+* R') (θ' : A →+* R')
    (hψ : ρ.comp ψ = ψ') (hθ : ρ.comp θ = θ') (h' : ψ'.comp i = θ')
    (x : PtsAt (baseChangeOver i J) ψ) :
    bcEquiv i J ψ' θ' h' (PtsAt.map _ ρ hψ x) = PtsAt.map J ρ hθ (bcEquiv i J ψ θ h x) := by
  subst h hθ
  simp only [bcEquiv, MulEquiv.trans_apply]
  rw [ptsPullback_map i J ψ ψ' ρ hψ x, ptsCongr_apply, ptsCongr_apply, PtsAt.map_map, PtsAt.map_map]
  exact PtsAt.map_congr J (by rw [RingHom.id_comp, RingHom.comp_id]) _ _ _

/-- A morphism of group objects realised on points by multiplicative maps is a monoid hom
(copy of `isMonHom_of_pts` in `TraceSpreadYonedaProof`, which cannot be imported here). -/
theorem isMonHom_of_pts' {K : Type u} [CommRing K] {X Y : Over (Spec (CommRingCat.of K))}
    [GrpObj X] [GrpObj Y] (ρ : X ⟶ Y)
    (ev : ∀ (R : Type u) [CommRing R] (θ : K →+* R), PtsAt X θ → PtsAt Y θ)
    (hρ : ∀ (R : Type u) [CommRing R] (θ : K →+* R) (x : PtsAt X θ), x ≫ ρ = ev R θ x)
    (hone : ∀ (R : Type u) [CommRing R] (θ : K →+* R), ev R θ 1 = 1)
    (hmul : ∀ (R : Type u) [CommRing R] (θ : K →+* R) (x y : PtsAt X θ),
      ev R θ (x * y) = ev R θ x * ev R θ y) : IsMonHom ρ := by
  refine ⟨?_, ?_⟩
  · apply hom_ext_pts
    intro R _ θ z
    have hz : z = CartesianMonoidalCategory.toUnit _ := Subsingleton.elim _ _
    have e1 : (z ≫ MonObj.one : PtsAt X θ) = 1 := by rw [Hom.one_def, hz]
    have e2 : (z ≫ MonObj.one : PtsAt Y θ) = 1 := by rw [Hom.one_def, hz]
    rw [← Category.assoc, e1, e2, hρ, hone]
  · apply hom_ext_pts
    intro R _ θ z
    have e1 : (z ≫ MonObj.mul : PtsAt X θ) =
        (z ≫ CartesianMonoidalCategory.fst _ _) * (z ≫ CartesianMonoidalCategory.snd _ _) := by
      rw [Hom.mul_def]; congr 1; exact CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
    have e2 : (z ≫ (ρ ⊗ₘ ρ) ≫ MonObj.mul : PtsAt Y θ) =
        ((z ≫ CartesianMonoidalCategory.fst _ _) ≫ ρ) * ((z ≫ CartesianMonoidalCategory.snd _ _) ≫ ρ) := by
      have : z ≫ (ρ ⊗ₘ ρ) = CartesianMonoidalCategory.lift
          ((z ≫ CartesianMonoidalCategory.fst _ _) ≫ ρ) ((z ≫ CartesianMonoidalCategory.snd _ _) ≫ ρ) :=
        CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
      rw [← Category.assoc, this, Hom.mul_def]
    rw [← Category.assoc, e1, hρ, e2, hρ, hρ, hmul]

end General

section Main

variable {k : Type u} [Field k] (h : k[X])
  (J : Over (Spec (CommRingCat.of (Localization.Away h)))) [GrpObj J]
  (k₁ : Type u) [Field k₁] [Algebra k k₁]
  (B₁ : Over (Spec (CommRingCat.of k₁))) [GrpObj B₁]
  (P₁ : PtsPairData k (Localization.Away h) J k₁ B₁)

theorem compat_ω {R : Type u} [CommRing R] (ω : A1 h k₁ →+* R) :
    ((ω.comp (ιk h k₁)).comp (algebraMap k k₁)) =
      (ω.comp (ιA h k₁)).comp (algebraMap k (Localization.Away h)) := by
  ext c
  simp only [RingHom.comp_apply, ιk_algebraMap, ιA_algebraMap_k]

/-- the natural family of maps `𝒜(ω) → 𝒥(ω)` induced by `P₁.τ`. -/
def eta (R : Type u) [CommRing R] (ω : A1 h k₁ →+* R) :
    PtsAt (baseChangeOver (ιk h k₁) B₁) ω → PtsAt (baseChangeOver (ιA h k₁) J) ω :=
  fun x => (bcEquiv (ιA h k₁) J ω (ω.comp (ιA h k₁)) rfl).symm
    (P₁.τ (ω.comp (ιk h k₁)) (ω.comp (ιA h k₁)) (compat_ω h k₁ ω)
      (bcEquiv (ιk h k₁) B₁ ω (ω.comp (ιk h k₁)) rfl x))

theorem eta_nat {R R' : Type u} [CommRing R] [CommRing R'] (ω : A1 h k₁ →+* R)
    (ω' : A1 h k₁ →+* R') (φ : R →+* R') (hφ : φ.comp ω = ω')
    (x : PtsAt (baseChangeOver (ιk h k₁) B₁) ω) :
    eta h J k₁ B₁ P₁ R' ω' (PtsAt.map _ φ hφ x) = PtsAt.map _ φ hφ (eta h J k₁ B₁ P₁ R ω x) := by
  have hB := bcEquiv_nat (ιk h k₁) B₁ ω (ω.comp (ιk h k₁)) rfl φ ω' (ω'.comp (ιk h k₁)) hφ
    (by rw [← hφ]; rfl) rfl x
  have hJ : ∀ z : PtsAt J (ω.comp (ιA h k₁)),
      (bcEquiv (ιA h k₁) J ω' (ω'.comp (ιA h k₁)) rfl).symm
        (PtsAt.map J φ (by rw [← hφ]; rfl) z) =
      PtsAt.map _ φ hφ ((bcEquiv (ιA h k₁) J ω (ω.comp (ιA h k₁)) rfl).symm z) := by
    intro z
    apply (bcEquiv (ιA h k₁) J ω' (ω'.comp (ιA h k₁)) rfl).injective
    rw [MulEquiv.apply_symm_apply,
      bcEquiv_nat (ιA h k₁) J ω (ω.comp (ιA h k₁)) rfl φ ω' (ω'.comp (ιA h k₁)) hφ
        (by rw [← hφ]; rfl) rfl, MulEquiv.apply_symm_apply]
  unfold eta
  rw [hB, P₁.nat _ _ (compat_ω h k₁ ω) φ _ _ (by rw [← hφ]; rfl) (by rw [← hφ]; rfl)
    (compat_ω h k₁ ω'), hJ]

theorem eta_one (R : Type u) [CommRing R] (ω : A1 h k₁ →+* R) : eta h J k₁ B₁ P₁ R ω 1 = 1 := by
  unfold eta
  rw [map_one, map_one, map_one]

theorem eta_mul (R : Type u) [CommRing R] (ω : A1 h k₁ →+* R) (x y) :
    eta h J k₁ B₁ P₁ R ω (x * y) = eta h J k₁ B₁ P₁ R ω x * eta h J k₁ B₁ P₁ R ω y := by
  unfold eta
  rw [map_mul, map_mul, map_mul]

theorem exists_tau :
    ∃ ρ : baseChangeOver (ιk h k₁) B₁ ⟶ baseChangeOver (ιA h k₁) J,
      ∀ (R : Type u) [CommRing R] (ω : A1 h k₁ →+* R) (x : PtsAt (baseChangeOver (ιk h k₁) B₁) ω),
        x ≫ ρ = eta h J k₁ B₁ P₁ R ω x :=
  exists_hom_of_pts_natTrans _ _ (eta h J k₁ B₁ P₁)
    (fun ω ω' φ hφ x => eta_nat h J k₁ B₁ P₁ ω ω' φ hφ x)

/-- the morphism `τsch`. -/
def tauSch : baseChangeOver (ιk h k₁) B₁ ⟶ baseChangeOver (ιA h k₁) J :=
  (exists_tau h J k₁ B₁ P₁).choose

theorem tauSch_spec (R : Type u) [CommRing R] (ω : A1 h k₁ →+* R)
    (x : PtsAt (baseChangeOver (ιk h k₁) B₁) ω) :
    x ≫ tauSch h J k₁ B₁ P₁ = eta h J k₁ B₁ P₁ R ω x :=
  (exists_tau h J k₁ B₁ P₁).choose_spec R ω x

theorem tauSch_isMonHom : IsMonHom (tauSch h J k₁ B₁ P₁) :=
  isMonHom_of_pts' _ (eta h J k₁ B₁ P₁) (tauSch_spec h J k₁ B₁ P₁)
    (eta_one h J k₁ B₁ P₁) (eta_mul h J k₁ B₁ P₁)

variable [Module.Finite k k₁] [IsAbelianScheme B₁] [IsAbelianScheme J]

instance abA : IsAbelianScheme (baseChangeOver (ιk h k₁) B₁) :=
  isAbelianScheme_pullback _ B₁

instance abJ : IsAbelianScheme (baseChangeOver (ιA h k₁) J) :=
  isAbelianScheme_pullback _ J

/-- The trace datum built from a point-level pair. -/
def mk : TraceData h J where
  k₁ := k₁
  fin := inferInstance
  B := B₁
  𝒜 := baseChangeOver (ιk h k₁) B₁
  𝒥 := baseChangeOver (ιA h k₁) J
  eA θ ψ₁ hh := bcEquiv (ιk h k₁) B₁ ψ₁ θ hh
  eJ ψ₁ ψ hh := bcEquiv (ιA h k₁) J ψ₁ ψ hh
  eA_nat θ ψ₁ hh ρ θ' ψ₁' hθ hψ h' x := bcEquiv_nat _ B₁ ψ₁ θ hh ρ ψ₁' θ' hψ hθ h' x
  eJ_nat ψ₁ ψ hh ρ ψ₁' ψ' hψ₁ hψ h' x := bcEquiv_nat _ J ψ₁ ψ hh ρ ψ₁' ψ' hψ₁ hψ h' x
  τsch := tauSch h J k₁ B₁ P₁
  mon := tauSch_isMonHom h J k₁ B₁ P₁

theorem tau_aux {R : Type u} [CommRing R] (ω : A1 h k₁ →+* R) (θ : k₁ →+* R)
    (ψ : Localization.Away h →+* R) (hθ : ω.comp (ιk h k₁) = θ) (hψ : ω.comp (ιA h k₁) = ψ)
    (hh : θ.comp (algebraMap k k₁) = ψ.comp (algebraMap k (Localization.Away h)))
    (x : PtsAt B₁ θ) :
    bcEquiv (ιA h k₁) J ω ψ hψ
      ((bcEquiv (ιk h k₁) B₁ ω θ hθ).symm x ≫ tauSch h J k₁ B₁ P₁) = P₁.τ θ ψ hh x := by
  subst hθ hψ
  rw [tauSch_spec]
  simp only [eta, MulEquiv.apply_symm_apply]

theorem mk_τ {R : Type u} [CommRing R] (θ : k₁ →+* R) (ψ : Localization.Away h →+* R)
    (hh : θ.comp (algebraMap k k₁) = ψ.comp (algebraMap k (Localization.Away h)))
    (x : PtsAt B₁ θ) : (mk h J k₁ B₁ P₁).τ θ ψ hh x = P₁.τ θ ψ hh x :=
  tau_aux h J k₁ B₁ P₁ (lift1 h k₁ θ ψ hh) θ ψ (lift1_comp_ιk h k₁ θ ψ hh)
    (lift1_comp_ιA h k₁ θ ψ hh) hh x

end Main

end KLOS.Descent.TD

end
