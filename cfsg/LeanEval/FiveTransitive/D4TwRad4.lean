module

public import LeanEval.FiveTransitive.D4TwRad3

public section

namespace CFSG.Applications.LeanEval.FiveTransitive

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley

attribute [local instance] commutatorElement

namespace D4Tw

theorem orb_nopar : ∀ m, (m = 2 ∨ m = 5) →
    par m ≠ rho m ∧ par m ≠ rho (rho m) ∧ par (rho m) ≠ m ∧ par (rho m) ≠ rho (rho m) ∧
      par (rho (rho m)) ≠ m ∧ par (rho (rho m)) ≠ rho m := by
  decide

section Orbit

variable {K : Type} [Field K] (σ : K →+* K)

/-- `pinnedX` of the radical root with index `i`. -/
noncomputable abbrev X (i : Fin 8) (c : K) : ModGL TwistTag.D4.tag K :=
  pinnedX TwistTag.D4.tag K (rad i) c

theorem X_add (i : Fin 8) (c d : K) : X i (c + d) = X i c * X i d := pinnedX_add _ _ _ _ _

theorem X_comm {i j : Fin 8} (h : j ≠ par i) (c d : K) : Commute (X i c) (X j d) :=
  commute_pinnedX_rad h c d

/-- coefficients -/
@[expose] noncomputable def a1 (K : Type) [Field K] (m : Fin 8) : K := eps K (rad m)
@[expose] noncomputable def a2 (K : Type) [Field K] (m : Fin 8) : K := eps K (rad (rho m)) * eps K (rad m)

/-- the norm-type element of the root groups of the `ρ`-orbit of `m`. -/
@[expose] noncomputable def Y (m : Fin 8) (c : K) : ModGL TwistTag.D4.tag K :=
  X m c * X (rho m) (a1 K m * σ c) * X (rho (rho m)) (a2 K m * σ (σ c))

variable {σ}

theorem triple_mul {G : Type*} [Group G] (p0 p1 p2 q0 q1 q2 : G) (c10 : Commute p1 q0)
    (c20 : Commute p2 q0) (c21 : Commute p2 q1) :
    p0 * p1 * p2 * (q0 * q1 * q2) = p0 * q0 * (p1 * q1) * (p2 * q2) := by
  rw [Commute.mul_mul_mul_comm (c20.mul_right c21) (p0 * p1) q2, c10.mul_mul_mul_comm p0 q1]

theorem Y_add {m : Fin 8} (hm : m = 2 ∨ m = 5) (c d : K) :
    Y σ m (c + d) = Y σ m c * Y σ m d := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := orb_nopar m hm
  unfold Y
  rw [triple_mul _ _ _ _ _ _ (X_comm h3.symm _ _) (X_comm h5.symm _ _) (X_comm h6.symm _ _)]
  simp only [map_add, mul_add, X_add]

theorem tw_X_idx (i : Fin 8) (c : K) :
    tw σ (X i c) = X (rho i) (eps K (rad i) * σ c) := by
  unfold X
  rw [tw_X σ (isRoot_rad i), rad_rho]

theorem sigma_eps_idx (i : Fin 8) : σ (eps K (rad i)) = eps K (rad i) := sigma_eps σ (isRoot_rad i)

theorem T0 (m : Fin 8) (c : K) : tw σ (X m c) = X (rho m) (a1 K m * σ c) := tw_X_idx m c

theorem T1 (m : Fin 8) (c : K) :
    tw σ (X (rho m) (a1 K m * σ c)) = X (rho (rho m)) (a2 K m * σ (σ c)) := by
  rw [tw_X_idx, map_mul, a1, sigma_eps_idx, a2, mul_assoc]

theorem T2 (hσ3 : ∀ c, σ (σ (σ c)) = c) (m : Fin 8) (c : K) :
    tw σ (X (rho (rho m)) (a2 K m * σ (σ c))) =
      X m (eps K (rad (rho (rho m))) * a2 K m * c) := by
  rw [tw_X_idx, rho_rho_rho, map_mul, a2, map_mul, sigma_eps_idx, sigma_eps_idx, hσ3]
  congr 1
  ring

theorem E_eq_one (hσ3 : ∀ c, σ (σ (σ c)) = c) (m : Fin 8) :
    eps K (rad (rho (rho m))) * a2 K m = 1 := by
  have h := tw_three σ hσ3 (X m 1)
  rw [T0, T1, T2 hσ3] at h
  have := pinnedX_injective _ _ _ h
  simpa using this

theorem Y_fixed (hσ3 : ∀ c, σ (σ (σ c)) = c) {m : Fin 8} (hm : m = 2 ∨ m = 5) (c : K) :
    tw σ (Y σ m c) = Y σ m c := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := orb_nopar m hm
  have e2 : tw σ (X (rho (rho m)) (a2 K m * σ (σ c))) = X m c := by
    rw [T2 hσ3, E_eq_one hσ3, one_mul]
  have comm01 : Commute (X m c) (X (rho m) (a1 K m * σ c) * X (rho (rho m)) (a2 K m * σ (σ c))) :=
    (X_comm h1.symm _ _).mul_right (X_comm h2.symm _ _)
  unfold Y
  rw [map_mul, map_mul, T0, T1, e2]
  exact comm01.eq.symm.trans (mul_assoc _ _ _).symm

end Orbit

end D4Tw

end CFSG.Applications.LeanEval.FiveTransitive
