module

public import LeanEval.FiveTransitive.D4TwRad4

public section

namespace CFSG.Applications.LeanEval.FiveTransitive

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley

attribute [local instance] commutatorElement

namespace D4Tw

theorem rad_height_pos : ∀ i, 0 < height (rad i) := by decide +kernel

theorem theta_height_pos : 0 < height theta := by decide +kernel

theorem rhoV_theta : rhoV theta = theta := by decide +kernel

section Mem

variable {K : Type} [Field K] (σ : K →+* K)

theorem X_mem_pos (i : Fin 8) (c : K) :
    X i c ∈ posUnipotent TwistTag.D4.tag K :=
  pinnedX_mem_rootSpan (S := {α | IsRoot TwistTag.D4.tag α ∧ 0 < height α})
    ⟨isRoot_rad i, rad_height_pos i⟩ c

theorem Xθ_mem_pos (c : K) :
    pinnedX TwistTag.D4.tag K theta c ∈ posUnipotent TwistTag.D4.tag K :=
  pinnedX_mem_rootSpan (S := {α | IsRoot TwistTag.D4.tag α ∧ 0 < height α})
    ⟨isRoot_theta, theta_height_pos⟩ c

theorem mem_G {g : ModGL TwistTag.D4.tag K} (hp : g ∈ posUnipotent TwistTag.D4.tag K)
    (ha : g ∈ adjointGroup TwistTag.D4.tag K) (hf : tw σ g = g) :
    g ∈ graphFixedRootGroup TwistTag.D4 K σ :=
  le_sup_left (a := graphFixedPosUnipotent TwistTag.D4 K σ)
    (Subgroup.mem_inf.2 ⟨hp, (mem_twistedFixedGroup_iff_twistHom _ _ _).2 ⟨ha, hf⟩⟩)

theorem eps_fixed (hσ3 : ∀ c, σ (σ (σ c)) = c) {i : Fin 8} (hi : rho i = i) :
    eps K (rad i) = 1 := by
  have h := E_eq_one (K := K) hσ3 i
  simp only [a2, hi] at h
  have h2 := (eps_spec K (isRoot_rad i)).1
  rw [← mul_assoc, h2, one_mul] at h
  exact h

theorem eps_theta (hσ3 : ∀ c, σ (σ (σ c)) = c) : eps K theta = 1 := by
  have key : ∀ c, tw σ (pinnedX TwistTag.D4.tag K theta c) =
      pinnedX TwistTag.D4.tag K theta (eps K theta * σ c) := fun c => by
    rw [tw_X σ isRoot_theta, rhoV_theta]
  have h := tw_three σ hσ3 (pinnedX TwistTag.D4.tag K theta 1)
  have he := sigma_eps σ (K := K) isRoot_theta
  have h2 := (eps_spec K isRoot_theta).1
  rw [key, key, key] at h
  simp only [map_one, mul_one, map_mul, he, h2] at h
  have := pinnedX_injective _ _ _ h
  simpa using this

theorem Xθ_fixed (hσ3 : ∀ c, σ (σ (σ c)) = c) {c : K} (hc : σ c = c) :
    tw σ (pinnedX TwistTag.D4.tag K theta c) = pinnedX TwistTag.D4.tag K theta c := by
  rw [tw_X σ isRoot_theta, rhoV_theta, eps_theta σ hσ3, hc, one_mul]

theorem X_fixed (hσ3 : ∀ c, σ (σ (σ c)) = c) {i : Fin 8} (hi : rho i = i) {c : K} (hc : σ c = c) :
    tw σ (X i c) = X i c := by
  rw [tw_X_idx, hi, eps_fixed σ hσ3 hi, hc, one_mul]

theorem X_mem_G (hσ3 : ∀ c, σ (σ (σ c)) = c) {i : Fin 8} (hi : rho i = i) {c : K} (hc : σ c = c) :
    X i c ∈ graphFixedRootGroup TwistTag.D4 K σ :=
  mem_G σ (X_mem_pos i c) (pinnedX_mem_adjointGroup _ _) (X_fixed σ hσ3 hi hc)

theorem Xθ_mem_G (hσ3 : ∀ c, σ (σ (σ c)) = c) {c : K} (hc : σ c = c) :
    pinnedX TwistTag.D4.tag K theta c ∈ graphFixedRootGroup TwistTag.D4 K σ :=
  mem_G σ (Xθ_mem_pos c) (pinnedX_mem_adjointGroup _ _) (Xθ_fixed σ hσ3 hc)

theorem Y_mem_G (hσ3 : ∀ c, σ (σ (σ c)) = c) {m : Fin 8} (hm : m = 2 ∨ m = 5) (c : K) :
    Y σ m c ∈ graphFixedRootGroup TwistTag.D4 K σ :=
  mem_G σ (mul_mem (mul_mem (X_mem_pos _ _) (X_mem_pos _ _)) (X_mem_pos _ _))
    (mul_mem (mul_mem (pinnedX_mem_adjointGroup _ _) (pinnedX_mem_adjointGroup _ _))
      (pinnedX_mem_adjointGroup _ _)) (Y_fixed hσ3 hm c)

end Mem

end D4Tw

end CFSG.Applications.LeanEval.FiveTransitive
