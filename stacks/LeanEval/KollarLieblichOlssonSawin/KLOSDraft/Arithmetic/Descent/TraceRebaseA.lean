module

public import Mathlib.RingTheory.Localization.BaseChange
public import Mathlib.RingTheory.TensorProduct.Maps
public import Mathlib.FieldTheory.IntermediateField.Basic

set_option maxSynthPendingDepth 3

/-!
# Rebasing localisations along an intermediate field

Algebra isomorphisms for the base-change step of the trace argument: for `k ⊆ k₁ ⊆ k̄` and
`f₁ ∈ k₁ ⊗ₖ A₀` there is a `k̄`-algebra isomorphism
`k̄ ⊗ₖ₁ (k₁ ⊗ₖ A₀)_{f₁} ≃ (k̄ ⊗ₖ A₀)_{f₀}`, where `f₀` is the image of `f₁`.

## Main results
* `KLOS.Descent.cancelE` : `k̄ ⊗ₖ₁ (k₁ ⊗ₖ A₀) ≃ₐ[k̄] k̄ ⊗ₖ A₀`.
* `KLOS.Descent.tensorAwayIso` : base change commutes with localisation at `f₁`.
-/

@[expose] public noncomputable section

open TensorProduct

universe u

namespace KLOS.Descent

variable {k : Type u} [Field k] (A₀ : Type u) [CommRing A₀] [Algebra k A₀]
  {kbar : Type u} [Field kbar] [Algebra k kbar] (k₁ : IntermediateField k kbar)

/-- `k₁ ⊗[k] A₀ → k̄ ⊗[k] A₀`. -/
abbrev pushT : k₁ ⊗[k] A₀ →ₐ[k] kbar ⊗[k] A₀ :=
  Algebra.TensorProduct.map k₁.val (AlgHom.id k A₀)

/-- step 1: `k̄ ⊗[k₁] S ≃ (k̄ ⊗[k₁] (k₁ ⊗ A₀))_{1 ⊗ f₁}` -/
def step1 (f₁ : k₁ ⊗[k] A₀) :
    kbar ⊗[k₁] Localization.Away f₁ ≃ₐ[kbar]
      Localization.Away ((1 : kbar) ⊗ₜ[k₁] f₁) :=
  IsLocalization.Away.tensorProductEquivTMulRight k₁ kbar f₁ _

/-- the cancel-base-change equivalence `k̄ ⊗[k₁] (k₁ ⊗[k] A₀) ≃ k̄ ⊗[k] A₀` -/
def cancelE : kbar ⊗[k₁] (k₁ ⊗[k] A₀) ≃ₐ[kbar] kbar ⊗[k] A₀ :=
  Algebra.TensorProduct.cancelBaseChange k k₁ kbar kbar A₀

theorem cancelE_one_tmul (f₁ : k₁ ⊗[k] A₀) :
    cancelE A₀ k₁ ((1 : kbar) ⊗ₜ[k₁] f₁) = pushT A₀ k₁ f₁ := by
  induction f₁ using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [tmul_add, map_add, hx, hy, map_add]
  | tmul a b => simp [cancelE, pushT, Algebra.smul_def]

/-- The structure map `A₀ → (k₁ ⊗[k] A₀)_{f₁}`. -/
def toS (f₁ : k₁ ⊗[k] A₀) : A₀ →+* Localization.Away f₁ :=
  (algebraMap (k₁ ⊗[k] A₀) (Localization.Away f₁)).comp
    (Algebra.TensorProduct.includeRight (R := k) (A := k₁) (B := A₀)).toRingHom

/-- step 2: localize the isomorphism `cancelE`. -/
def step2 (f₁ : k₁ ⊗[k] A₀) :
    Localization.Away ((1 : kbar) ⊗ₜ[k₁] f₁) ≃ₐ[kbar] Localization.Away (pushT A₀ k₁ f₁) := by
  refine AlgEquiv.ofRingEquiv (f := IsLocalization.ringEquivOfRingEquiv
    (Localization.Away ((1 : kbar) ⊗ₜ[k₁] f₁)) (Localization.Away (pushT A₀ k₁ f₁))
    (cancelE A₀ k₁).toRingEquiv (M := Submonoid.powers ((1 : kbar) ⊗ₜ[k₁] f₁))
    (T := Submonoid.powers (pushT A₀ k₁ f₁)) ?_) ?_
  · rw [Submonoid.map_powers]; simp [cancelE_one_tmul]
  · intro c
    rw [IsScalarTower.algebraMap_apply kbar (kbar ⊗[k₁] (k₁ ⊗[k] A₀))
      (Localization.Away ((1 : kbar) ⊗ₜ[k₁] f₁)) c, IsLocalization.ringEquivOfRingEquiv_eq]
    have := (cancelE A₀ k₁).commutes c
    rw [show ((cancelE A₀ k₁).toRingEquiv) (algebraMap kbar _ c) = algebraMap kbar _ c from this]
    exact (IsScalarTower.algebraMap_apply kbar (kbar ⊗[k] A₀) _ c).symm

theorem step2_algebraMap (f₁ : k₁ ⊗[k] A₀) (y : kbar ⊗[k₁] (k₁ ⊗[k] A₀)) :
    step2 A₀ k₁ f₁ (algebraMap _ _ y) = algebraMap _ _ (cancelE A₀ k₁ y) := by
  simp only [step2, AlgEquiv.ofRingEquiv_apply]
  exact IsLocalization.ringEquivOfRingEquiv_eq
    (S := Localization.Away ((1 : kbar) ⊗ₜ[k₁] f₁)) (Q := Localization.Away (pushT A₀ k₁ f₁))
    (M := Submonoid.powers ((1 : kbar) ⊗ₜ[k₁] f₁)) (T := Submonoid.powers (pushT A₀ k₁ f₁))
    (j := (cancelE A₀ k₁).toRingEquiv) _ y

/-- **(a)** `k̄ ⊗[k₁] (k₁ ⊗[k] A₀)_{f₁} ≃ (k̄ ⊗[k] A₀)_{f₀}`. -/
def tensorAwayIso (f₁ : k₁ ⊗[k] A₀) :
    kbar ⊗[k₁] Localization.Away f₁ ≃ₐ[kbar] Localization.Away (pushT A₀ k₁ f₁) :=
  (step1 A₀ k₁ f₁).trans (step2 A₀ k₁ f₁)

theorem tensorAwayIso_comp (f₁ : k₁ ⊗[k] A₀) :
    (tensorAwayIso A₀ k₁ f₁).toRingEquiv.toRingHom.comp
      ((Algebra.TensorProduct.includeRight (R := k₁) (A := kbar)
        (B := Localization.Away f₁)).toRingHom.comp (toS A₀ k₁ f₁)) =
    (algebraMap (kbar ⊗[k] A₀) (Localization.Away (pushT A₀ k₁ f₁))).comp
      (Algebra.TensorProduct.includeRight (R := k) (A := kbar) (B := A₀)).toRingHom := by
  ext a
  simp only [RingHom.coe_comp, Function.comp_apply, AlgEquiv.toRingEquiv_eq_coe,
    RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
    Algebra.TensorProduct.includeRight_apply, toS, tensorAwayIso]
  have h1 : step1 A₀ k₁ f₁ ((1 : kbar) ⊗ₜ[k₁] (algebraMap (k₁ ⊗[k] A₀) (Localization.Away f₁)
      ((1 : k₁) ⊗ₜ[k] a))) = algebraMap _ _ ((1 : kbar) ⊗ₜ[k₁] ((1 : k₁) ⊗ₜ[k] a)) :=
    by simp [step1]
  have h2 : cancelE A₀ k₁ ((1 : kbar) ⊗ₜ[k₁] ((1 : k₁) ⊗ₜ[k] a)) = (1 : kbar) ⊗ₜ[k] a := by
    simp [cancelE]
  show step2 A₀ k₁ f₁ (step1 A₀ k₁ f₁ _) = _
  rw [h1, step2_algebraMap, h2]

end KLOS.Descent
end
