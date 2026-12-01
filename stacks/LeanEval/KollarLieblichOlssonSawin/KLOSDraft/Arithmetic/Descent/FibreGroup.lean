module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.BaseChangeMain
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.FibreYoneda
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.NTDTrace

set_option maxSynthPendingDepth 3

/-!
# `fibre_group`: the fibre `𝒥_a` of the trace datum as a group scheme over `k₁`
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  Polynomial TensorProduct KLOS.Neron.Spec

universe u

namespace KLOS.Descent

variable {k : Type u} [Field k] {f : k[X]} {J : Over (Spec (CommRingCat.of (Localization.Away f)))}
  [GrpObj J] (Tr : TraceData f J) (a : k) (ha : f.eval a ≠ 0)

/-- the point `a ∈ k₁`. -/
def fgPt : Tr.k₁ := algebraMap k Tr.k₁ a

theorem fgPt_ne (ha : f.eval a ≠ 0) : (f.map (algebraMap k Tr.k₁)).eval (fgPt Tr a) ≠ 0 := by
  unfold fgPt
  rw [Polynomial.eval_map_algebraMap, Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval]
  exact (map_ne_zero_iff _ (algebraMap k Tr.k₁).injective).mpr ha

/-- evaluation `k₁[X]_f → k₁` at `a`. -/
def fgEv : A1 f Tr.k₁ →+* Tr.k₁ :=
  (evalAway (f.map (algebraMap k Tr.k₁)) (fgPt Tr a) (fgPt_ne Tr a ha)).toRingHom

/-- the fibre `𝒥_a`. -/
abbrev fgH : Over (Spec (CommRingCat.of Tr.k₁)) := baseChangeOver (fgEv Tr a ha) Tr.𝒥

/-- the ring map `k[X]_f → R` for `θ : k₁ → R` through `a`. -/
def fgψ {R : Type u} [CommRing R] (θ : Tr.k₁ →+* R) : Localization.Away f →+* R :=
  (θ.comp (fgEv Tr a ha)).comp (ιA f Tr.k₁)

theorem fgψ_compat {R : Type u} [CommRing R] (θ : Tr.k₁ →+* R) :
    θ.comp (algebraMap k Tr.k₁) = (fgψ Tr a ha θ).comp (algebraMap k (Localization.Away f)) := by
  ext c
  simp only [fgψ, fgEv, RingHom.coe_comp, Function.comp_apply]
  rw [ιA_algebraMap_k, IsScalarTower.algebraMap_apply k Tr.k₁ (A1 f Tr.k₁) c]
  congr 1
  exact ((evalAway (f.map (algebraMap k Tr.k₁)) (fgPt Tr a) (fgPt_ne Tr a ha)).commutes
    (algebraMap k Tr.k₁ c)).symm

/-- `𝒥_a(R) ≃ J(R)` (over `ψ`). -/
def fgE {R : Type u} [CommRing R] (θ : Tr.k₁ →+* R) :
    PtsAt (fgH Tr a ha) θ ≃* PtsAt J (fgψ Tr a ha θ) :=
  (ptsPullback (fgEv Tr a ha) Tr.𝒥 θ).trans (Tr.eJ (θ.comp (fgEv Tr a ha)) (fgψ Tr a ha θ) rfl)

theorem fgψ_nat {R R' : Type u} [CommRing R] [CommRing R'] (θ : Tr.k₁ →+* R) (θ' : Tr.k₁ →+* R')
    (φ : R →+* R') (h : φ.comp θ = θ') : φ.comp (fgψ Tr a ha θ) = fgψ Tr a ha θ' := by
  subst h; rfl

theorem fgE_nat {R R' : Type u} [CommRing R] [CommRing R'] (θ : Tr.k₁ →+* R) (θ' : Tr.k₁ →+* R')
    (φ : R →+* R') (h : φ.comp θ = θ') (y : PtsAt (fgH Tr a ha) θ) :
    fgE Tr a ha θ' (PtsAt.map _ φ h y) =
      PtsAt.map J φ (fgψ_nat Tr a ha θ θ' φ h) (fgE Tr a ha θ y) := by
  unfold fgE
  simp only [MulEquiv.trans_apply]
  rw [ptsPullback_map _ _ θ θ' φ h]
  exact Tr.eJ_nat (θ.comp (fgEv Tr a ha)) (fgψ Tr a ha θ) rfl φ (θ'.comp (fgEv Tr a ha))
    (fgψ Tr a ha θ') (by subst h; rfl) (fgψ_nat Tr a ha θ θ' φ h) rfl _

/-- the transformation `B(R) → 𝒥_a(R)`. -/
def fgη {R : Type u} [CommRing R] (θ : Tr.k₁ →+* R) : PtsAt Tr.B θ →* PtsAt (fgH Tr a ha) θ :=
  (fgE Tr a ha θ).symm.toMonoidHom.comp (Tr.τ θ (fgψ Tr a ha θ) (fgψ_compat Tr a ha θ))

theorem fgη_nat {R R' : Type u} [CommRing R] [CommRing R'] (θ : Tr.k₁ →+* R) (θ' : Tr.k₁ →+* R')
    (φ : R →+* R') (h : φ.comp θ = θ') (x : PtsAt Tr.B θ) :
    fgη Tr a ha θ' (PtsAt.map Tr.B φ h x) = PtsAt.map _ φ h (fgη Tr a ha θ x) := by
  apply (fgE Tr a ha θ').injective
  simp only [fgη, MonoidHom.comp_apply, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_coe,
    MulEquiv.apply_symm_apply]
  rw [fgE_nat Tr a ha θ θ' φ h, MulEquiv.apply_symm_apply]
  exact Tr.nat θ (fgψ Tr a ha θ) _ φ θ' (fgψ Tr a ha θ') h (fgψ_nat Tr a ha θ θ' φ h) _ x

theorem fgEv_algebraMap_X : fgEv Tr a ha (algebraMap (Polynomial Tr.k₁) (A1 f Tr.k₁) Polynomial.X) =
    fgPt Tr a := by
  simp [fgEv, evalAway]

theorem fgψ_eq {L : Type u} [Field L] [Algebra k L] (θ : Tr.k₁ →+* L)
    (hθ : θ.comp (algebraMap k Tr.k₁) = algebraMap k L) (p : L) (hp : p = algebraMap k L a)
    (h : IsUnit (Polynomial.aeval p f)) : fgψ Tr a ha θ = (evalAwayR f p h).toRingHom := by
  refine IsLocalization.ringHom_ext (Submonoid.powers f) (Polynomial.ringHom_ext (fun c => ?_) ?_)
  · have e1 : algebraMap k[X] (Localization.Away f) (Polynomial.C c) =
        algebraMap k (Localization.Away f) c := by
      rw [← Polynomial.algebraMap_eq]
      exact (IsScalarTower.algebraMap_apply k k[X] (Localization.Away f) c).symm
    show fgψ Tr a ha θ (algebraMap k[X] (Localization.Away f) (Polynomial.C c)) =
      evalAwayR f p h (algebraMap k[X] (Localization.Away f) (Polynomial.C c))
    have hR : evalAwayR f p h (algebraMap k[X] (Localization.Away f) (Polynomial.C c)) =
        algebraMap k L c := by
      rw [evalAwayR_algebraMap]; simp
    have hL : fgψ Tr a ha θ (algebraMap k[X] (Localization.Away f) (Polynomial.C c)) =
        algebraMap k L c := by
      rw [e1]
      have := congrArg (fun φ => φ c) (fgψ_compat Tr a ha θ)
      simp only [RingHom.comp_apply] at this
      rw [← this]
      exact congrArg (fun φ => φ c) hθ
    rw [hR, hL]
  · show fgψ Tr a ha θ (algebraMap k[X] (Localization.Away f) Polynomial.X) =
      evalAwayR f p h (algebraMap k[X] (Localization.Away f) Polynomial.X)
    rw [evalAwayR_algebraMap, Polynomial.aeval_X, hp]
    simp only [fgψ, RingHom.comp_apply]
    rw [ιA_algebraMap]
    simp only [Polynomial.map_X]
    rw [fgEv_algebraMap_X, fgPt]
    exact congrArg (fun φ => φ a) hθ

theorem fgH_comm [IsCommMonObj J] : IsCommMonObj (fgH Tr a ha) := by
  refine KLOS.MordellWeil.Weak.Spreading.isCommMonObj_of_pts_comm _ fun T _ ψ x y => ?_
  apply (fgE Tr a ha ψ).injective
  rw [map_mul, map_mul, mul_comm]

theorem fg_exists_ρ :
    ∃ ρ : Tr.B ⟶ fgH Tr a ha, ∀ (R : Type u) [CommRing R] (θ : Tr.k₁ →+* R) (x : PtsAt Tr.B θ),
      x ≫ ρ = fgη Tr a ha θ x :=
  exists_hom_of_pts_natTrans Tr.B (fgH Tr a ha) (fun R _ θ => fgη Tr a ha θ)
    (fun θ θ' φ h x => fgη_nat Tr a ha θ θ' φ h x)

theorem fg_isMonHom (ρ : Tr.B ⟶ fgH Tr a ha)
    (hρ : ∀ (R : Type u) [CommRing R] (θ : Tr.k₁ →+* R) (x : PtsAt Tr.B θ),
      x ≫ ρ = fgη Tr a ha θ x) : IsMonHom ρ := by
  refine ⟨?_, ?_⟩
  · apply hom_ext_pts
    intro R _ θ z
    have hz : z = CartesianMonoidalCategory.toUnit _ := Subsingleton.elim _ _
    have e1 : (z ≫ MonObj.one : PtsAt Tr.B θ) = 1 := by rw [Hom.one_def, hz]
    have e2 : (z ≫ MonObj.one : PtsAt (fgH Tr a ha) θ) = 1 := by rw [Hom.one_def, hz]
    rw [← Category.assoc, e1, e2, hρ, map_one]
  · apply hom_ext_pts
    intro R _ θ z
    have e1 : (z ≫ MonObj.mul : PtsAt Tr.B θ) =
        (z ≫ CartesianMonoidalCategory.fst _ _) * (z ≫ CartesianMonoidalCategory.snd _ _) := by
      rw [Hom.mul_def]; congr 1; exact CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
    have e2 : (z ≫ (ρ ⊗ₘ ρ) ≫ MonObj.mul : PtsAt (fgH Tr a ha) θ) =
        ((z ≫ CartesianMonoidalCategory.fst _ _) ≫ ρ) * ((z ≫ CartesianMonoidalCategory.snd _ _) ≫ ρ) := by
      have : z ≫ (ρ ⊗ₘ ρ) = CartesianMonoidalCategory.lift
          ((z ≫ CartesianMonoidalCategory.fst _ _) ≫ ρ) ((z ≫ CartesianMonoidalCategory.snd _ _) ≫ ρ) :=
        CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
      rw [← Category.assoc, this, Hom.mul_def]
    rw [← Category.assoc, e1, hρ, e2, hρ, hρ, map_mul]

theorem ptsCongr_map {A B B' : Type u} [CommRing A] [CommRing B] [CommRing B']
    (J : Over (Spec (CommRingCat.of A))) [GrpObj J] {ψ ψ' : A →+* B} {χ χ' : A →+* B'}
    (e : ψ = ψ') (e' : χ = χ') (r : B →+* B') (h : r.comp ψ = χ) (h' : r.comp ψ' = χ')
    (x : PtsAt J ψ) :
    PtsAt.map J r h' (ptsCongr J e x) = ptsCongr J e' (PtsAt.map J r h x) := by
  subst e; subst e'; rfl

theorem tau_congr {R : Type u} [CommRing R] (θ : Tr.k₁ →+* R) {ψ ψ' : Localization.Away f →+* R}
    (e : ψ = ψ') (h : θ.comp (algebraMap k Tr.k₁) = ψ.comp (algebraMap k (Localization.Away f)))
    (h' : θ.comp (algebraMap k Tr.k₁) = ψ'.comp (algebraMap k (Localization.Away f)))
    (x : PtsAt Tr.B θ) : ptsCongr J e (Tr.τ θ ψ h x) = Tr.τ θ ψ' h' x := by
  subst e; rfl

/-- **`fibre_group`.** -/
theorem fibre_group_proof [IsCommMonObj J] (Tr : TraceData f J) (a : k) (ha : f.eval a ≠ 0) :
    ∃ (H : Over (Spec (CommRingCat.of Tr.k₁))) (_ : GrpObj H) (_ : IsCommMonObj H)
      (_ : LocallyOfFiniteType H.hom) (_ : QuasiCompact H.hom)
      (ρ : Tr.B ⟶ H) (_ : IsMonHom ρ)
      (e : ∀ (L : Type u) [Field L] [Algebra k L] (θ : Tr.k₁ →+* L)
        (_ : θ.comp (algebraMap k Tr.k₁) = algebraMap k L) (p : L) (_ : p = algebraMap k L a)
        (h : IsUnit (Polynomial.aeval p f)), PtsAt H θ ≃* PtsAt J (evalAwayR f p h).toRingHom),
      (∀ (L : Type u) [Field L] [Algebra k L] (θ : Tr.k₁ →+* L)
        (hθ : θ.comp (algebraMap k Tr.k₁) = algebraMap k L) (p : L) (hp : p = algebraMap k L a)
        (h : IsUnit (Polynomial.aeval p f)) (x : PtsAt Tr.B θ),
        e L θ hθ p hp h (x ≫ ρ) =
          Tr.τ θ (evalAwayR f p h).toRingHom (Tr.compat_pt L θ hθ p h) x) ∧
      (∀ (L L' : Type u) [Field L] [Algebra k L] [Field L'] [Algebra k L'] (ι : L →ₐ[k] L')
        (θ : Tr.k₁ →+* L) (θ' : Tr.k₁ →+* L') (hθι : ι.toRingHom.comp θ = θ')
        (hθ : θ.comp (algebraMap k Tr.k₁) = algebraMap k L)
        (hθ' : θ'.comp (algebraMap k Tr.k₁) = algebraMap k L') (p : L) (hp : p = algebraMap k L a)
        (hp' : ι p = algebraMap k L' a) (h : IsUnit (Polynomial.aeval p f))
        (h' : IsUnit (Polynomial.aeval (ι p) f)) (y : PtsAt H θ),
        e L' θ' hθ' (ι p) hp' h' (PtsAt.map H ι.toRingHom hθι y) =
          FibMap f J ι p h h' (e L θ hθ p hp h y)) := by
  obtain ⟨ρ, hρ⟩ := fg_exists_ρ Tr a ha
  haveI : LocallyOfFiniteType (fgH Tr a ha).hom := by
    show LocallyOfFiniteType (pullback.snd Tr.𝒥.hom _); infer_instance
  haveI : QuasiCompact (fgH Tr a ha).hom := by
    show QuasiCompact (pullback.snd Tr.𝒥.hom _); infer_instance
  haveI := fgH_comm Tr a ha
  refine ⟨fgH Tr a ha, inferInstance, inferInstance, inferInstance, inferInstance, ρ,
    fg_isMonHom Tr a ha ρ hρ,
    fun L _ _ θ hθ p hp h => (fgE Tr a ha θ).trans (ptsCongr J (fgψ_eq Tr a ha θ hθ p hp h)),
    ?_, ?_⟩
  · intro L _ _ θ hθ p hp h x
    simp only [MulEquiv.trans_apply]
    rw [hρ]
    simp only [fgη, MonoidHom.comp_apply, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_coe,
      MulEquiv.apply_symm_apply]
    exact tau_congr Tr θ _ _ _ x
  · intro L L' _ _ _ _ ι θ θ' hθι hθ hθ' p hp hp' h h' y
    simp only [MulEquiv.trans_apply]
    rw [fgE_nat Tr a ha θ θ' ι.toRingHom hθι y]
    exact (ptsCongr_map J (fgψ_eq Tr a ha θ hθ p hp h) (fgψ_eq Tr a ha θ' hθ' (ι p) hp' h')
      ι.toRingHom _ _ (fgE Tr a ha θ y)).symm

end KLOS.Descent
end
