module

public import LeanEval.FiveTransitive.E6TwRad6
public import LeanEval.FiveTransitive.E6TwField

public section

namespace CFSG.Applications.LeanEval.FiveTransitive

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley

attribute [local instance] commutatorElement

namespace E6Tw

/-- conditions making the `ρ`-orbit of `a` (and of `par a`) a pair of commuting root groups. -/
@[expose] def OrbOK (a : Fin 20) : Prop :=
  rho a ≠ a ∧ rho a ≠ par a ∧ a ≠ par (rho a) ∧ par a ≠ rho (par a) ∧ rho (par a) ≠ a ∧
    par a ≠ par (rho (par a)) ∧ rho (par a) ≠ par (par a)

instance (a : Fin 20) : Decidable (OrbOK a) := by unfold OrbOK; infer_instance

theorem F0_smul {K : Type} [Field K] (σ : K →+* K) (l : F0 σ) (c : K) : l • c = (l : K) * c := rfl

section Ratio

variable {K : Type} [Field K] [Fintype K] (σ : K →+* K) (hσ2 : ∀ c, σ (σ c) = c) (hne : σ ≠ RingHom.id K)
include hσ2 hne

theorem ratio_mem {s : K} (h : eps K theta * σ s = s) : s / uθ σ hne ∈ F0 σ := by
  apply mem_F0
  have he := (eps_spec K isRoot_theta).1
  have hu := (uθ_spec σ hσ2 hne).2
  have h0 : eps K theta ≠ 0 := eps_ne theta isRoot_theta
  have hs : σ s = eps K theta * s := by
    have := congrArg (fun x => eps K theta * x) h
    simp only [← mul_assoc, he, one_mul] at this
    exact this
  have hu' : σ (uθ σ hne) = eps K theta * uθ σ hne := by
    have := congrArg (fun x => eps K theta * x) hu
    simp only [← mul_assoc, he, one_mul] at this
    exact this
  have hn := (uθ_spec σ hσ2 hne).1
  rw [map_div₀, hs, hu']
  field_simp

omit hσ2 hne in
theorem sigma_comm_value {x y : ModGL TwistTag.E6.tag K} {s : K} (hx : tw σ x = x) (hy : tw σ y = y)
    (h : ⁅x, y⁆ = pinnedX TwistTag.E6.tag K theta s) : eps K theta * σ s = s := by
  have h1 : tw σ ⁅x, y⁆ = ⁅x, y⁆ := by rw [map_commutatorElement, hx, hy]
  rw [h, tw_X σ isRoot_theta, rhoV_theta] at h1
  exact pinnedX_injective _ _ _ h1

theorem Sg_fixed {a : Fin 20} (ho : OrbOK a) (c d : K) :
    eps K theta * σ (Sg σ a c d) = Sg σ a c d := by
  obtain ⟨o1, o2, o3, o4, o5, o6, o7⟩ := ho
  exact sigma_comm_value σ (Y_fixed hσ2 o2 o3 c) (Y_fixed hσ2 o7 o6 d)
    (comm_Y_Y σ o4 o1 c d)

/-- the `F_q`-valued pairing of the orbit of `a` with the orbit of `par a`. -/
@[expose] noncomputable def bOrb {a : Fin 20} (ho : OrbOK a) : K →ₗ[F0 σ] K →ₗ[F0 σ] F0 σ :=
  LinearMap.mk₂ (F0 σ)
    (fun c d => ⟨Sg σ a c d / uθ σ hne, ratio_mem σ hσ2 hne (Sg_fixed σ hσ2 hne ho c d)⟩)
    (fun c c' d => by
      apply Subtype.ext
      simp only [Sg, map_add, Subfield.coe_add]
      ring)
    (fun l c d => by
      apply Subtype.ext
      have hl := hF0 σ l
      simp only [Sg, F0_smul, smul_eq_mul, map_mul, hl, Subfield.coe_mul]
      ring)
    (fun c d d' => by
      apply Subtype.ext
      simp only [Sg, map_add, Subfield.coe_add]
      ring)
    (fun l c d => by
      apply Subtype.ext
      have hl := hF0 σ l
      simp only [Sg, F0_smul, smul_eq_mul, map_mul, hl, Subfield.coe_mul]
      ring)

omit hσ2 hne in
theorem rho_par_fixed {r : Fin 20} (hr : rho r = r) : rho (par r) = par r := by rw [rho_par, hr]

/-- the `F_q`-valued pairing coefficient of a pair of `ρ`-fixed radical roots. -/
@[expose] noncomputable def mFix {r : Fin 20} (hr : rho r = r) : F0 σ :=
  ⟨(cstE r : K) * uR σ hne r * uR σ hne (par r) / uθ σ hne, ratio_mem σ hσ2 hne (by
    have h := sigma_comm_value σ (X_fixed σ hσ2 hne hr 1)
      (X_fixed σ hσ2 hne (rho_par_fixed hr) 1)
      (comm_pinnedX_rad_par_E6 (R := K) r (uR σ hne r * ((1 : F0 σ) : K))
        (uR σ hne (par r) * ((1 : F0 σ) : K)))
    simpa [mul_assoc] using h)⟩

theorem comm_fix {r : Fin 20} (hr : rho r = r) (a c : F0 σ) :
    ⁅X r (uR σ hne r * (a : K)), X (par r) (uR σ hne (par r) * (c : K))⁆ =
      pinnedX TwistTag.E6.tag K theta (uθ σ hne * ((mFix σ hσ2 hne hr * a * c : F0 σ) : K)) := by
  rw [show X r (uR σ hne r * (a : K)) = pinnedX TwistTag.E6.tag K (rad r) (uR σ hne r * (a : K))
    from rfl, show X (par r) (uR σ hne (par r) * (c : K)) = pinnedX TwistTag.E6.tag K
      (rad (par r)) (uR σ hne (par r) * (c : K)) from rfl, comm_pinnedX_rad_par_E6]
  congr 1
  have hn := (uθ_spec σ hσ2 hne).1
  simp only [mFix, Subfield.coe_mul]
  field_simp

theorem mFix_ne {r : Fin 20} (hr : rho r = r) : mFix σ hσ2 hne hr ≠ 0 := by
  intro h
  have h1 : ((mFix σ hσ2 hne hr : F0 σ) : K) = 0 := by rw [h]; rfl
  have hn := (uθ_spec σ hσ2 hne).1
  have hr1 := (uR_spec σ hσ2 hne r).1
  have hr2 := (uR_spec σ hσ2 hne (par r)).1
  simp only [mFix, div_eq_zero_iff, mul_eq_zero] at h1
  rcases h1 with ((h | h) | h) | h
  · rcases cstE_unit r with e | e <;> rw [e] at h <;> simp at h
  · exact hr1 h
  · exact hr2 h
  · exact hn h

omit hσ2 hne in
theorem cstE_ne (i : Fin 20) : (cstE i : K) ≠ 0 := by
  rcases cstE_unit i with h | h <;> rw [h] <;> simp

theorem bOrb_nd {a : Fin 20} (ho : OrbOK a) {c : K} (hc : c ≠ 0) :
    ∃ d : K, bOrb σ hσ2 hne ho c d ≠ 0 := by
  by_contra hall
  push Not at hall
  have h := ded2 σ hne ((cstE a : K) * c)
    ((cstE (rho a) : K) * (eps K (rad a) * σ c) * eps K (rad (par a))) (fun d => by
      have h0 := congrArg (fun x : F0 σ => (x : K)) (hall d)
      have hn := (uθ_spec σ hσ2 hne).1
      simp only [bOrb, LinearMap.mk₂_apply, Subfield.coe_zero, div_eq_zero_iff, hn, or_false] at h0
      rw [Sg] at h0
      linear_combination h0)
  exact mul_ne_zero (cstE_ne a) hc h.1

end Ratio

end E6Tw

end CFSG.Applications.LeanEval.FiveTransitive
