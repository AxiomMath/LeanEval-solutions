module

public import LeanEval.FiveTransitive.E6TwRad2

public section

namespace CFSG.Applications.LeanEval.FiveTransitive

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley

attribute [local instance] commutatorElement

namespace E6Tw

section Orbit

variable {K : Type} [Field K] (σ : K →+* K)

/-- `pinnedX` of the radical root with index `i`. -/
noncomputable abbrev X (i : Fin 20) (c : K) : ModGL TwistTag.E6.tag K :=
  pinnedX TwistTag.E6.tag K (rad i) c

theorem X_add (i : Fin 20) (c d : K) : X i (c + d) = X i c * X i d := pinnedX_add _ _ _ _ _

theorem X_comm {i j : Fin 20} (h : j ≠ par i) (c d : K) : Commute (X i c) (X j d) :=
  commute_pinnedX_rad_E6 h c d

theorem tw_X_idx (i : Fin 20) (c : K) :
    tw σ (X i c) = X (rho i) (eps K (rad i) * σ c) := by
  unfold X
  rw [tw_X σ (isRoot_rad i), rad_rho]

theorem sigma_eps_idx (i : Fin 20) : σ (eps K (rad i)) = eps K (rad i) := sigma_eps σ (isRoot_rad i)

theorem eps_ne (γ : Vec) (h : IsRoot TwistTag.E6.tag γ) : eps K γ ≠ 0 := by
  intro h0
  have := (eps_spec K h).1
  rw [h0] at this; simp at this

/-- the norm-type element of the root groups of the `ρ`-orbit of `r`. -/
@[expose] noncomputable def Y (r : Fin 20) (c : K) : ModGL TwistTag.E6.tag K :=
  X r c * X (rho r) (eps K (rad r) * σ c)

variable {σ}

theorem E_eq_one (hσ2 : ∀ c, σ (σ c) = c) (r : Fin 20) :
    eps K (rad (rho r)) * eps K (rad r) = 1 := by
  have h := tw_two σ hσ2 (X r 1)
  rw [tw_X_idx, tw_X_idx, rho_rho, map_mul, sigma_eps_idx, hσ2] at h
  have := pinnedX_injective _ _ _ h
  simpa [mul_assoc] using this

theorem Y_add {r : Fin 20} (h1 : rho r ≠ par r) (h2 : r ≠ par (rho r)) (c d : K) :
    Y σ r (c + d) = Y σ r c * Y σ r d := by
  unfold Y
  rw [map_add, mul_add, X_add, X_add]
  exact (X_comm h1 (c := _) (d := _)).mul_mul_mul_comm _ _

theorem Y_fixed (hσ2 : ∀ c, σ (σ c) = c) {r : Fin 20} (h1 : rho r ≠ par r) (h2 : r ≠ par (rho r))
    (c : K) : tw σ (Y σ r c) = Y σ r c := by
  have e1 : tw σ (X (rho r) (eps K (rad r) * σ c)) = X r c := by
    rw [tw_X_idx, rho_rho, map_mul, sigma_eps_idx, hσ2, ← mul_assoc, E_eq_one hσ2, one_mul]
  unfold Y
  rw [map_mul, tw_X_idx, e1]
  exact (X_comm h2 _ _).eq

end Orbit

end E6Tw

end CFSG.Applications.LeanEval.FiveTransitive
