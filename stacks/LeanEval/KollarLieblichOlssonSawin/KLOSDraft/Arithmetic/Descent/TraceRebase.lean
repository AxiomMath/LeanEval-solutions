module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.TraceBridge
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.TraceSpreadYoneda
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.TraceNormBase
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.TraceRebaseA

set_option maxSynthPendingDepth 3
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false

/-!
# D-i: re-basing the maximal pair from `k̄` to a finite subextension `k₁ ⊆ k̄` (stubs)

Setting: `k ⊆ k₁ ⊆ k̄`, `A₀ = k[X]_f`, `f₁ ∈ k₁ ⊗[k] A₀` with image `f₀ ∈ k̄ ⊗[k] A₀`,
`S = (k₁ ⊗[k] A₀)_{f₁}` (a `k₁`-algebra), `T = (k̄ ⊗[k] A₀)_{f₀}`.
* (a) `tensorAwayIso : k̄ ⊗[k₁] S ≃ₐ[k̄] T`, compatible with the maps from `A₀`.
* (b) `exists_Jbc_iso`: `J_S ⊗ (k̄ ⊗ S) ≅ Jloc f₀ (Jbar k̄ J)` transported along (a), as group objects.
* (c) `ptsPairOfTau`: a scheme-level homomorphism `τ : B × Spec T ⟶ Jloc f₀ (Jbar k̄ J)` gives a
  point-level pair `PtsPairData k₁ S J_S k̄ B` (defined directly on points through `evalAt`), with
  `ptsPairOfTau_spec` comparing it with `evalAt τ`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  CartesianMonoidalCategory Polynomial TensorProduct
open scoped CategoryTheory.MonObj
open KLOS.Neron.Spec

universe u

namespace KLOS.Descent


section JSdef

variable {k : Type u} [Field k] (f : k[X])
  (J : Over (Spec (CommRingCat.of (Localization.Away f)))) [GrpObj J]
  {kbar : Type u} [Field kbar] [Algebra k kbar] (k₁ : IntermediateField k kbar)
  (f₁ : k₁ ⊗[k] Localization.Away f)

/-- `J_S = J ×_{A₀} Spec S`, `S = (k₁ ⊗ A₀)_{f₁}`. -/
abbrev JS : Over (Spec (CommRingCat.of (Localization.Away f₁))) :=
  JbcG (toS (Localization.Away f) k₁ f₁) J

end JSdef

section Pair

variable {k : Type u} [Field k] (f : k[X])
  (J : Over (Spec (CommRingCat.of (Localization.Away f)))) [GrpObj J]
  {kbar : Type u} [Field kbar] [Algebra k kbar] (k₁ : IntermediateField k kbar)
  (f₁ : k₁ ⊗[k] Localization.Away f)

/-- `f₀ ∈ k̄ ⊗ A₀`, the image of `f₁`. -/
abbrev f₀Of : kbar ⊗[k] Localization.Away f := pushT (Localization.Away f) k₁ f₁

/-- Projection `Jloc f₀ (Jbar k̄ J)(χ) → Jbar k̄ J(χ ∘ (Ā → T))`. -/
def projL {R : Type u} [CommRing R] (χ : Localization.Away (f₀Of f k₁ f₁) →+* R) :
    PtsAt (Jloc (f₀Of f k₁ f₁) (Jbar kbar J)) χ →
      PtsAt (Jbar kbar J) (χ.comp (algebraMap (kbar ⊗[k] Localization.Away f)
        (Localization.Away (f₀Of f k₁ f₁)))) :=
  fun y => pullProj (algebraMap (kbar ⊗[k] Localization.Away f)
      (Localization.Away (f₀Of f k₁ f₁))) (Jbar kbar J) χ rfl y

theorem projL_mul {R : Type u} [CommRing R] (χ : Localization.Away (f₀Of f k₁ f₁) →+* R)
    (y z : PtsAt (Jloc (f₀Of f k₁ f₁) (Jbar kbar J)) χ) :
    projL f J k₁ f₁ χ (y * z) = projL f J k₁ f₁ χ y * projL f J k₁ f₁ χ z :=
  pullProj_mul (algebraMap (kbar ⊗[k] Localization.Away f)
      (Localization.Away (f₀Of f k₁ f₁))) (Jbar kbar J) χ rfl y z

theorem projL_map {R R' : Type u} [CommRing R] [CommRing R']
    (χ : Localization.Away (f₀Of f k₁ f₁) →+* R) (χ' : Localization.Away (f₀Of f k₁ f₁) →+* R')
    (ρ : R →+* R') (hρ : ρ.comp χ = χ')
    (y : PtsAt (Jloc (f₀Of f k₁ f₁) (Jbar kbar J)) χ) :
    projL f J k₁ f₁ χ' (PtsAt.map _ ρ hρ y) =
      PtsAt.map (Jbar kbar J) ρ (by rw [← hρ]; rfl) (projL f J k₁ f₁ χ y) :=
  pullProj_map (algebraMap (kbar ⊗[k] Localization.Away f)
      (Localization.Away (f₀Of f k₁ f₁))) (Jbar kbar J) χ rfl ρ χ' hρ _ rfl
      (by rw [← hρ]; rfl) y

/-- Projection `Jloc f₀ (Jbar k̄ J)(χ) → J(θ')` for `χ : (k̄ ⊗ A₀)_{f₀} → R`. -/
def projJ {R : Type u} [CommRing R] (χ : Localization.Away (f₀Of f k₁ f₁) →+* R)
    {θ' : Localization.Away f →+* R}
    (hθ : χ.comp ((algebraMap (kbar ⊗[k] Localization.Away f)
      (Localization.Away (f₀Of f k₁ f₁))).comp
      (Algebra.TensorProduct.includeRight (R := k) (A := kbar) (B := Localization.Away f)).toRingHom)
      = θ') :
    PtsAt (Jloc (f₀Of f k₁ f₁) (Jbar kbar J)) χ → PtsAt J θ' :=
  fun y => pullProj (Algebra.TensorProduct.includeRight (R := k) (A := kbar)
      (B := Localization.Away f)).toRingHom J
    (χ.comp (algebraMap (kbar ⊗[k] Localization.Away f) (Localization.Away (f₀Of f k₁ f₁))))
    hθ (projL f J k₁ f₁ χ y)

theorem projJ_mul {R : Type u} [CommRing R] (χ : Localization.Away (f₀Of f k₁ f₁) →+* R)
    {θ' : Localization.Away f →+* R}
    (hθ : χ.comp ((algebraMap (kbar ⊗[k] Localization.Away f)
      (Localization.Away (f₀Of f k₁ f₁))).comp
      (Algebra.TensorProduct.includeRight (R := k) (A := kbar) (B := Localization.Away f)).toRingHom)
      = θ')
    (y z : PtsAt (Jloc (f₀Of f k₁ f₁) (Jbar kbar J)) χ) :
    projJ f J k₁ f₁ χ hθ (y * z) = projJ f J k₁ f₁ χ hθ y * projJ f J k₁ f₁ χ hθ z := by
  unfold projJ
  rw [projL_mul]
  exact pullProj_mul (Algebra.TensorProduct.includeRight (R := k) (A := kbar) (B := Localization.Away f)).toRingHom J (χ.comp (algebraMap (kbar ⊗[k] Localization.Away f) (Localization.Away (f₀Of f k₁ f₁)))) hθ _ _

theorem projJ_map {R R' : Type u} [CommRing R] [CommRing R']
    (χ : Localization.Away (f₀Of f k₁ f₁) →+* R) (χ' : Localization.Away (f₀Of f k₁ f₁) →+* R')
    (ρ : R →+* R') (hρ : ρ.comp χ = χ')
    {θ : Localization.Away f →+* R} {θ' : Localization.Away f →+* R'}
    (hθ : χ.comp ((algebraMap (kbar ⊗[k] Localization.Away f)
      (Localization.Away (f₀Of f k₁ f₁))).comp
      (Algebra.TensorProduct.includeRight (R := k) (A := kbar) (B := Localization.Away f)).toRingHom)
      = θ)
    (hθ' : χ'.comp ((algebraMap (kbar ⊗[k] Localization.Away f)
      (Localization.Away (f₀Of f k₁ f₁))).comp
      (Algebra.TensorProduct.includeRight (R := k) (A := kbar) (B := Localization.Away f)).toRingHom)
      = θ') (hρθ : ρ.comp θ = θ')
    (y : PtsAt (Jloc (f₀Of f k₁ f₁) (Jbar kbar J)) χ) :
    projJ f J k₁ f₁ χ' hθ' (PtsAt.map _ ρ hρ y) =
      PtsAt.map J ρ hρθ (projJ f J k₁ f₁ χ hθ y) := by
  unfold projJ
  rw [projL_map f J k₁ f₁ χ χ' ρ hρ]
  exact pullProj_map (Algebra.TensorProduct.includeRight (R := k) (A := kbar) (B := Localization.Away f)).toRingHom J (χ.comp (algebraMap (kbar ⊗[k] Localization.Away f) (Localization.Away (f₀Of f k₁ f₁)))) hθ ρ (χ'.comp (algebraMap (kbar ⊗[k] Localization.Away f) (Localization.Away (f₀Of f k₁ f₁)))) (by rw [← hρ]; rfl) _ hθ' hρθ _

section Chi

variable {R : Type u} [CommRing R] (θ : kbar →+* R) (ψ : Localization.Away f₁ →+* R)
  (h : θ.comp (algebraMap k₁ kbar) = ψ.comp (algebraMap k₁ (Localization.Away f₁)))

/-- The ring map `T = (k̄ ⊗ A₀)_{f₀} → R` attached to `θ, ψ`: `(θ ⊗ ψ) ∘ tensorAwayIso⁻¹`. -/
def chiOf : Localization.Away (f₀Of f k₁ f₁) →+* R :=
  (tensLift k₁ kbar (Localization.Away f₁) θ ψ h).comp
    (tensorAwayIso (Localization.Away f) k₁ f₁).symm.toRingEquiv.toRingHom

theorem chiOf_kbar :
    (chiOf f k₁ f₁ θ ψ h).comp (algebraMap kbar (Localization.Away (f₀Of f k₁ f₁))) = θ := by
  ext c
  have h1 := RingHom.congr_fun (tensLift_left k₁ kbar (Localization.Away f₁) θ ψ h) c
  have h2 : (tensorAwayIso (Localization.Away f) k₁ f₁).symm
      (algebraMap kbar (Localization.Away (f₀Of f k₁ f₁)) c) =
      Algebra.TensorProduct.includeLeftRingHom (R := k₁) c := by
    rw [AlgEquiv.commutes]; rfl
  simp only [chiOf, RingHom.coe_comp, Function.comp_apply, AlgEquiv.toRingEquiv_eq_coe,
    RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
  exact (congrArg _ h2).trans h1

theorem chiOf_loc : (chiOf f k₁ f₁ θ ψ h).comp ((algebraMap (kbar ⊗[k] Localization.Away f)
      (Localization.Away (f₀Of f k₁ f₁))).comp
      (Algebra.TensorProduct.includeRight (R := k) (A := kbar) (B := Localization.Away f)).toRingHom)
    = ψ.comp (toS (Localization.Away f) k₁ f₁) := by
  rw [← tensorAwayIso_comp]
  ext a
  have := RingHom.congr_fun (tensLift_right k₁ kbar (Localization.Away f₁) θ ψ h)
    (toS (Localization.Away f) k₁ f₁ a)
  simpa [chiOf] using this

theorem chiOf_nat {R' : Type u} [CommRing R'] (ρ : R →+* R') (θ' : kbar →+* R')
    (ψ' : Localization.Away f₁ →+* R')
    (h' : θ'.comp (algebraMap k₁ kbar) = ψ'.comp (algebraMap k₁ (Localization.Away f₁)))
    (hθ : ρ.comp θ = θ') (hψ : ρ.comp ψ = ψ') :
    ρ.comp (chiOf f k₁ f₁ θ ψ h) = chiOf f k₁ f₁ θ' ψ' h' := by
  unfold chiOf
  rw [← RingHom.comp_assoc]
  congr 1
  exact tensLift_unique k₁ kbar (Localization.Away f₁) θ' ψ' h' _
    (by rw [RingHom.comp_assoc, tensLift_left, hθ]) (by rw [RingHom.comp_assoc, tensLift_right, hψ])

end Chi

variable {B : Over (Spec (CommRingCat.of kbar))} [GrpObj B]

/-- `x ↦ τ(x)` projected to `J(θ')`, for a ring map `χ : T → R` over `θ : k̄ → R`. -/
def tauAux (τ : (baseChangeFun kbar (Localization.Away (f₀Of f k₁ f₁))).obj B ⟶
      Jloc (f₀Of f k₁ f₁) (Jbar kbar J))
    {R : Type u} [CommRing R] (χ : Localization.Away (f₀Of f k₁ f₁) →+* R) (θ : kbar →+* R)
    (hχθ : χ.comp (algebraMap kbar (Localization.Away (f₀Of f k₁ f₁))) = θ)
    {θ' : Localization.Away f →+* R}
    (hθ : χ.comp ((algebraMap (kbar ⊗[k] Localization.Away f)
      (Localization.Away (f₀Of f k₁ f₁))).comp
      (Algebra.TensorProduct.includeRight (R := k) (A := kbar) (B := Localization.Away f)).toRingHom)
      = θ') (x : PtsAt B θ) : PtsAt J θ' :=
  letI : Algebra kbar R := θ.toAlgebra
  letI : Algebra (Localization.Away (f₀Of f k₁ f₁)) R := χ.toAlgebra
  haveI : IsScalarTower kbar (Localization.Away (f₀Of f k₁ f₁)) R :=
    IsScalarTower.of_algebraMap_eq (fun c => (RingHom.congr_fun hχθ c).symm)
  projJ f J k₁ f₁ χ hθ (evalAt τ (x : constPts B R))

theorem tauAux_mul (τ : (baseChangeFun kbar (Localization.Away (f₀Of f k₁ f₁))).obj B ⟶
      Jloc (f₀Of f k₁ f₁) (Jbar kbar J)) [IsMonHom τ]
    {R : Type u} [CommRing R] (χ : Localization.Away (f₀Of f k₁ f₁) →+* R) (θ : kbar →+* R)
    (hχθ : χ.comp (algebraMap kbar (Localization.Away (f₀Of f k₁ f₁))) = θ)
    {θ' : Localization.Away f →+* R}
    (hθ : χ.comp ((algebraMap (kbar ⊗[k] Localization.Away f)
      (Localization.Away (f₀Of f k₁ f₁))).comp
      (Algebra.TensorProduct.includeRight (R := k) (A := kbar) (B := Localization.Away f)).toRingHom)
      = θ') (x y : PtsAt B θ) :
    tauAux f J k₁ f₁ τ χ θ hχθ hθ (x * y) =
      tauAux f J k₁ f₁ τ χ θ hχθ hθ x * tauAux f J k₁ f₁ τ χ θ hχθ hθ y := by
  unfold tauAux
  letI : Algebra kbar R := θ.toAlgebra
  letI : Algebra (Localization.Away (f₀Of f k₁ f₁)) R := χ.toAlgebra
  haveI : IsScalarTower kbar (Localization.Away (f₀Of f k₁ f₁)) R :=
    IsScalarTower.of_algebraMap_eq (fun c => (RingHom.congr_fun hχθ c).symm)
  rw [← projJ_mul]
  congr 1
  exact evalAt_mul_pt τ (x : constPts B R) y

theorem tauAux_map (τ : (baseChangeFun kbar (Localization.Away (f₀Of f k₁ f₁))).obj B ⟶
      Jloc (f₀Of f k₁ f₁) (Jbar kbar J))
    {R R' : Type u} [CommRing R] [CommRing R'] (ρ : R →+* R')
    (χ : Localization.Away (f₀Of f k₁ f₁) →+* R) (χ' : Localization.Away (f₀Of f k₁ f₁) →+* R')
    (hρχ : ρ.comp χ = χ') (θ : kbar →+* R) (θ₂ : kbar →+* R') (hρθ : ρ.comp θ = θ₂)
    (hχθ : χ.comp (algebraMap kbar (Localization.Away (f₀Of f k₁ f₁))) = θ)
    (hχθ' : χ'.comp (algebraMap kbar (Localization.Away (f₀Of f k₁ f₁))) = θ₂)
    {ϑ : Localization.Away f →+* R} {ϑ' : Localization.Away f →+* R'}
    (hθ : χ.comp ((algebraMap (kbar ⊗[k] Localization.Away f)
      (Localization.Away (f₀Of f k₁ f₁))).comp
      (Algebra.TensorProduct.includeRight (R := k) (A := kbar) (B := Localization.Away f)).toRingHom)
      = ϑ)
    (hθ' : χ'.comp ((algebraMap (kbar ⊗[k] Localization.Away f)
      (Localization.Away (f₀Of f k₁ f₁))).comp
      (Algebra.TensorProduct.includeRight (R := k) (A := kbar) (B := Localization.Away f)).toRingHom)
      = ϑ') (hρϑ : ρ.comp ϑ = ϑ') (x : PtsAt B θ) :
    tauAux f J k₁ f₁ τ χ' θ₂ hχθ' hθ' (PtsAt.map B ρ hρθ x) =
      PtsAt.map J ρ hρϑ (tauAux f J k₁ f₁ τ χ θ hχθ hθ x) := by
  unfold tauAux
  letI : Algebra kbar R := θ.toAlgebra
  letI : Algebra (Localization.Away (f₀Of f k₁ f₁)) R := χ.toAlgebra
  haveI : IsScalarTower kbar (Localization.Away (f₀Of f k₁ f₁)) R :=
    IsScalarTower.of_algebraMap_eq (fun c => (RingHom.congr_fun hχθ c).symm)
  letI : Algebra kbar R' := θ₂.toAlgebra
  letI : Algebra (Localization.Away (f₀Of f k₁ f₁)) R' := χ'.toAlgebra
  haveI : IsScalarTower kbar (Localization.Away (f₀Of f k₁ f₁)) R' :=
    IsScalarTower.of_algebraMap_eq (fun c => (RingHom.congr_fun hχθ' c).symm)
  let ρa : R →ₐ[kbar] R' := { ρ with commutes' := fun c => RingHom.congr_fun hρθ c }
  have := evalAt_natural (A := Localization.Away (f₀Of f k₁ f₁)) ρa hρχ τ (x : constPts B R)
  have e : evalAt τ (PtsAt.map B ρ hρθ x : constPts B R') =
      PtsAt.map _ ρ hρχ (evalAt τ (x : constPts B R)) := this.symm
  rw [e, projJ_map f J k₁ f₁ χ χ' ρ hρχ hθ hθ' hρϑ]

/-- **(c)** the point-level pair attached to a scheme-level homomorphism `τ` over
`T = (k̄ ⊗ A₀)_{f₀}`: for `θ : k̄ → R`, `ψ : S → R` agreeing on `k₁`, the `R`-algebra structure
over `T` is `χ = (θ ⊗ ψ) ∘ (tensorAwayIso)⁻¹`, and `x ∈ B(R)` goes to `τ(x) ∈ J_loc(R)`, projected
to `J(R)` and lifted to `J_S(R)`. -/
def ptsPairOfTau
    (τ : (baseChangeFun kbar (Localization.Away (f₀Of f k₁ f₁))).obj B ⟶
      Jloc (f₀Of f k₁ f₁) (Jbar kbar J)) [IsMonHom τ] :
    PtsPairData k₁ (Localization.Away f₁) (JS f J k₁ f₁) kbar B where
  τ θ ψ h := MonoidHom.mk' (fun x => pullLift (toS (Localization.Away f) k₁ f₁) J ψ rfl
      (tauAux f J k₁ f₁ τ (chiOf f k₁ f₁ θ ψ h) θ (chiOf_kbar f k₁ f₁ θ ψ h)
        (chiOf_loc f k₁ f₁ θ ψ h) x)) (by
    intro x y
    rw [tauAux_mul, pullLift_mul])
  nat θ ψ h ρ θ' ψ' hθ hψ h' x := by
    have hχ := chiOf_nat f k₁ f₁ θ ψ h ρ θ' ψ' h' hθ hψ
    show pullLift _ J ψ' rfl (tauAux f J k₁ f₁ τ _ θ' _ _ (PtsAt.map B ρ hθ x)) =
      PtsAt.map (JS f J k₁ f₁) ρ hψ (pullLift _ J ψ rfl (tauAux f J k₁ f₁ τ _ θ _ _ x))
    rw [tauAux_map f J k₁ f₁ τ ρ _ _ hχ θ θ' hθ _ _ _ _ (by rw [← RingHom.comp_assoc, hψ])]
    exact pullLift_map _ J ψ rfl ρ ψ' hψ _ rfl (by rw [← RingHom.comp_assoc, hψ]) _

theorem spec_hθ {R : Type u} [CommRing R] (χ : Localization.Away (f₀Of f k₁ f₁) →+* R)
    (ψ : Localization.Away f₁ →+* R)
    (hψ : ψ = χ.comp ((tensorAwayIso (Localization.Away f) k₁ f₁).toRingEquiv.toRingHom.comp
        (Algebra.TensorProduct.includeRight (R := k₁) (A := kbar)
          (B := Localization.Away f₁)).toRingHom)) :
    χ.comp ((algebraMap (kbar ⊗[k] Localization.Away f)
      (Localization.Away (f₀Of f k₁ f₁))).comp
      (Algebra.TensorProduct.includeRight (R := k) (A := kbar) (B := Localization.Away f)).toRingHom)
      = ψ.comp (toS (Localization.Away f) k₁ f₁) := by
  rw [hψ, ← tensorAwayIso_comp, RingHom.comp_assoc]
  rfl

theorem tauAux_congr (τ : (baseChangeFun kbar (Localization.Away (f₀Of f k₁ f₁))).obj B ⟶
      Jloc (f₀Of f k₁ f₁) (Jbar kbar J))
    {R : Type u} [CommRing R] (χ χ' : Localization.Away (f₀Of f k₁ f₁) →+* R) (e : χ = χ')
    (θ : kbar →+* R)
    (h₁ : χ.comp (algebraMap kbar (Localization.Away (f₀Of f k₁ f₁))) = θ)
    (h₂ : χ'.comp (algebraMap kbar (Localization.Away (f₀Of f k₁ f₁))) = θ)
    {θ' : Localization.Away f →+* R}
    (h₃ : χ.comp ((algebraMap (kbar ⊗[k] Localization.Away f)
      (Localization.Away (f₀Of f k₁ f₁))).comp
      (Algebra.TensorProduct.includeRight (R := k) (A := kbar) (B := Localization.Away f)).toRingHom)
      = θ')
    (h₄ : χ'.comp ((algebraMap (kbar ⊗[k] Localization.Away f)
      (Localization.Away (f₀Of f k₁ f₁))).comp
      (Algebra.TensorProduct.includeRight (R := k) (A := kbar) (B := Localization.Away f)).toRingHom)
      = θ') (x : PtsAt B θ) :
    tauAux f J k₁ f₁ τ χ θ h₁ h₃ x = tauAux f J k₁ f₁ τ χ' θ h₂ h₄ x := by
  subst e; rfl

/-- (c), the comparison with `tauAux` (= `projJ ∘ evalAt τ`, see `ptsPairOfTau_spec_evalAt`):
for `θ : k̄ → R`, `χ : T → R` over `θ`, and `ψ = χ ∘ tensorAwayIso ∘ includeRight`, the pair
evaluated at `x ∈ B(R)` is `τ(x)` projected to `J(R)` and lifted to `J_S(R)`. -/
theorem ptsPairOfTau_spec
    (τ : (baseChangeFun kbar (Localization.Away (f₀Of f k₁ f₁))).obj B ⟶
      Jloc (f₀Of f k₁ f₁) (Jbar kbar J)) [IsMonHom τ] {R : Type u} [CommRing R]
    (θ : kbar →+* R) (χ : Localization.Away (f₀Of f k₁ f₁) →+* R)
    (hχθ : χ.comp (algebraMap kbar (Localization.Away (f₀Of f k₁ f₁))) = θ)
    (ψ : Localization.Away f₁ →+* R)
    (hψ : ψ = χ.comp ((tensorAwayIso (Localization.Away f) k₁ f₁).toRingEquiv.toRingHom.comp
        (Algebra.TensorProduct.includeRight (R := k₁) (A := kbar)
          (B := Localization.Away f₁)).toRingHom))
    (h : θ.comp (algebraMap k₁ kbar) = ψ.comp (algebraMap k₁ (Localization.Away f₁)))
    (x : PtsAt B θ) :
    pullProj (toS (Localization.Away f) k₁ f₁) J ψ rfl ((ptsPairOfTau f J k₁ f₁ τ).τ θ ψ h x) =
      tauAux f J k₁ f₁ τ χ θ hχθ (spec_hθ f k₁ f₁ χ ψ hψ) x := by
  have hχ : chiOf f k₁ f₁ θ ψ h = χ := by
    have : χ.comp (tensorAwayIso (Localization.Away f) k₁ f₁).toRingEquiv.toRingHom =
        tensLift k₁ kbar (Localization.Away f₁) θ ψ h := by
      refine tensLift_unique k₁ kbar (Localization.Away f₁) θ ψ h _ ?_ ?_
      · ext c
        have h2 : (tensorAwayIso (Localization.Away f) k₁ f₁)
            (Algebra.TensorProduct.includeLeftRingHom (R := k₁) c) =
            algebraMap kbar (Localization.Away (f₀Of f k₁ f₁)) c := (AlgEquiv.commutes _ c)
        simp only [RingHom.coe_comp, Function.comp_apply, AlgEquiv.toRingEquiv_eq_coe,
          RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
        exact (congrArg χ h2).trans (RingHom.congr_fun hχθ c)
      · rw [hψ]; rfl
    rw [chiOf, ← this]
    ext a
    simp
  show pullProj _ J ψ rfl (pullLift _ J ψ rfl
    (tauAux f J k₁ f₁ τ _ _ (chiOf_kbar f k₁ f₁ θ ψ h) _ x)) = _
  rw [pullProj_pullLift]
  exact tauAux_congr f J k₁ f₁ τ _ _ hχ θ _ hχθ _ (spec_hθ f k₁ f₁ χ ψ hψ) x

/-- The `evalAt` form of `tauAux`, for the `R`-algebra structures induced by `θ` and `χ`. -/
theorem tauAux_eq_evalAt
    (τ : (baseChangeFun kbar (Localization.Away (f₀Of f k₁ f₁))).obj B ⟶
      Jloc (f₀Of f k₁ f₁) (Jbar kbar J)) {R : Type u} [CommRing R]
    (θ : kbar →+* R) (χ : Localization.Away (f₀Of f k₁ f₁) →+* R)
    (hχθ : χ.comp (algebraMap kbar (Localization.Away (f₀Of f k₁ f₁))) = θ)
    {θ' : Localization.Away f →+* R}
    (hθ : χ.comp ((algebraMap (kbar ⊗[k] Localization.Away f)
      (Localization.Away (f₀Of f k₁ f₁))).comp
      (Algebra.TensorProduct.includeRight (R := k) (A := kbar) (B := Localization.Away f)).toRingHom)
      = θ') (x : PtsAt B θ) :
    letI : Algebra kbar R := θ.toAlgebra
    letI : Algebra (Localization.Away (f₀Of f k₁ f₁)) R := χ.toAlgebra
    haveI : IsScalarTower kbar (Localization.Away (f₀Of f k₁ f₁)) R :=
      IsScalarTower.of_algebraMap_eq (fun c => (RingHom.congr_fun hχθ c).symm)
    tauAux f J k₁ f₁ τ χ θ hχθ hθ x = projJ f J k₁ f₁ χ hθ (evalAt τ (x : constPts B R)) := rfl

end Pair

end KLOS.Descent

end
