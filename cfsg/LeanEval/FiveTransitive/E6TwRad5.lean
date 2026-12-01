module

public import LeanEval.FiveTransitive.E6TwRad4

public section

namespace CFSG.Applications.LeanEval.FiveTransitive

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley

attribute [local instance] commutatorElement

namespace E6Tw

section Hom

variable {K : Type} [Field K] (σ : K →+* K) (hσ2 : ∀ c, σ (σ c) = c) (hne : σ ≠ RingHom.id K)

/-- `a ↦ u a` from the fixed field into `K`, multiplicatively. -/
@[expose] noncomputable def mulHom (u : K) : Multiplicative (F0 σ) →* Multiplicative K :=
  AddMonoidHom.toMultiplicative
    ((AddMonoidHom.mulLeft u).comp ((F0 σ).subtype : F0 σ →+* K).toAddMonoidHom)

theorem mulHom_apply (u : K) (c : Multiplicative (F0 σ)) :
    mulHom σ u c = Multiplicative.ofAdd (u * ((c.toAdd : F0 σ) : K)) := rfl

omit hσ2 hne in
theorem sigma_mul_fixed (u : K) (a : F0 σ) : σ (u * (a : K)) = σ u * (a : K) := by
  rw [map_mul, hF0]

/-- the scalar for the (σ-fixed) radical root with index `r`. -/
@[expose] noncomputable def uR (r : Fin 20) : K := uFor σ hne (eps K (rad r))

/-- the scalar for the highest root. -/
@[expose] noncomputable def uθ : K := uFor σ hne (eps K theta)

include hσ2 hne

theorem uR_spec (r : Fin 20) : uR σ hne r ≠ 0 ∧ eps K (rad r) * σ (uR σ hne r) = uR σ hne r :=
  uFor_spec σ hσ2 hne (eps_sq (K := K) (isRoot_rad r))

theorem uθ_spec : uθ σ hne ≠ 0 ∧ eps K theta * σ (uθ σ hne) = uθ σ hne :=
  uFor_spec σ hσ2 hne (eps_sq (K := K) isRoot_theta)

theorem X_fixed {r : Fin 20} (hr : rho r = r) (a : F0 σ) :
    tw σ (X r (uR σ hne r * (a : K))) = X r (uR σ hne r * (a : K)) := by
  rw [tw_X_idx, hr, sigma_mul_fixed, ← mul_assoc, (uR_spec σ hσ2 hne r).2]

theorem Xθ_fixed (a : F0 σ) :
    tw σ (pinnedX TwistTag.E6.tag K theta (uθ σ hne * (a : K))) =
      pinnedX TwistTag.E6.tag K theta (uθ σ hne * (a : K)) := by
  rw [tw_X σ isRoot_theta, rhoV_theta, sigma_mul_fixed, ← mul_assoc, (uθ_spec σ hσ2 hne).2]

theorem X_mem_G {r : Fin 20} (hr : rho r = r) (a : F0 σ) :
    X r (uR σ hne r * (a : K)) ∈ G σ :=
  mem_G σ (X_mem_pos r _) (pinnedX_mem_adjointGroup _ _) (X_fixed σ hσ2 hne hr a)

theorem Xθ_mem_G (a : F0 σ) :
    pinnedX TwistTag.E6.tag K theta (uθ σ hne * (a : K)) ∈ G σ :=
  mem_G σ (Xθ_mem_pos _) (pinnedX_mem_adjointGroup _ _) (Xθ_fixed σ hσ2 hne a)

omit hne in
theorem Y_mem_G {r : Fin 20} (h1 : rho r ≠ par r) (h2 : r ≠ par (rho r)) (c : K) :
    Y σ r c ∈ G σ :=
  mem_G σ (mul_mem (X_mem_pos _ _) (X_mem_pos _ _))
    (mul_mem (pinnedX_mem_adjointGroup _ _) (pinnedX_mem_adjointGroup _ _))
    (Y_fixed hσ2 h1 h2 c)

/-- root group of a fixed radical root. -/
@[expose] noncomputable def xFix (r : Fin 20) (hr : rho r = r) : Multiplicative (F0 σ) →* G σ :=
  ((pinnedHom TwistTag.E6.tag K (rad r)).comp (mulHom σ (uR σ hne r))).codRestrict (G σ)
    (fun c => X_mem_G σ hσ2 hne hr c.toAdd)

/-- the central root group `Z`. -/
@[expose] noncomputable def zG : Multiplicative (F0 σ) →* G σ :=
  ((pinnedHom TwistTag.E6.tag K theta).comp (mulHom σ (uθ σ hne))).codRestrict (G σ)
    (fun c => Xθ_mem_G σ hσ2 hne c.toAdd)

omit hne in
/-- root group of a `ρ`-orbit. -/
@[expose] noncomputable def YHom {r : Fin 20} (h1 : rho r ≠ par r) (h2 : r ≠ par (rho r)) :
    Multiplicative K →* G σ where
  toFun c := ⟨Y σ r c.toAdd, Y_mem_G σ hσ2 h1 h2 _⟩
  map_one' := Subtype.ext (by
    simp only [toAdd_one, Y, map_zero, mul_zero]
    change X r 0 * X (rho r) 0 = 1
    simp [X, pinnedX_zero])
  map_mul' c d := Subtype.ext (Y_add h1 h2 c.toAdd d.toAdd)

theorem coe_xFix {r : Fin 20} (hr : rho r = r) (a : F0 σ) :
    ((xFix σ hσ2 hne r hr (Multiplicative.ofAdd a) : G σ) : ModGL TwistTag.E6.tag K) =
      X r (uR σ hne r * (a : K)) := rfl

theorem coe_zG (a : F0 σ) :
    ((zG σ hσ2 hne (Multiplicative.ofAdd a) : G σ) : ModGL TwistTag.E6.tag K) =
      pinnedX TwistTag.E6.tag K theta (uθ σ hne * (a : K)) := rfl

omit hne in
theorem coe_YHom {r : Fin 20} (h1 : rho r ≠ par r) (h2 : r ≠ par (rho r)) (c : K) :
    ((YHom σ hσ2 h1 h2 (Multiplicative.ofAdd c) : G σ) : ModGL TwistTag.E6.tag K) = Y σ r c := rfl

theorem zG_injective : Function.Injective (zG σ hσ2 hne) := by
  intro a b h
  have h1 := congrArg Subtype.val h
  change pinnedX TwistTag.E6.tag K theta (uθ σ hne * _) =
    pinnedX TwistTag.E6.tag K theta (uθ σ hne * _) at h1
  have := mul_left_cancel₀ (uθ_spec σ hσ2 hne).1 (pinnedX_injective _ _ _ h1)
  exact Multiplicative.toAdd.injective (Subtype.ext this)

end Hom

end E6Tw

end CFSG.Applications.LeanEval.FiveTransitive
