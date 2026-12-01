module

public import LeanEval.FiveTransitive.D4TwRad6
public import LeanEval.FiveTransitive.D4TwField

public section

namespace CFSG.Applications.LeanEval.FiveTransitive

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley

attribute [local instance] commutatorElement

namespace D4Tw

section Forms

variable {K : Type} [Field K] [Fintype K] (σ : K →+* K)

/-- pairing of orbit `A` (index 2) with orbit `B` (index 5) -/
noncomputable def Sab (c d : K) : K := (big K).B (fC (Y σ 2 c)) (fC (Y σ 5 d))

/-- pairing of orbit `B` with orbit `A` -/
noncomputable def Sba (d c : K) : K := (big K).B (fC (Y σ 5 d)) (fC (Y σ 2 c))

theorem Sba_formula (d c : K) :
    Sba σ d c =
      (cst 5 : K) * (d * (a2 K 2 * σ (σ c))) + (cst 6 : K) * ((a1 K 5 * σ d) * c) +
        (cst 7 : K) * ((a2 K 5 * σ (σ d)) * (a1 K 2 * σ c)) := by
  unfold Sba
  rw [B_eq, fC_Y, fC_Y]
  simp [Fin.sum_univ_eight, Pi.single_apply, rho, par]

theorem Sab_eq (c d : K) :
    Sab σ c d =
      (cst 2 : K) * (c * (a1 K 5 * σ d)) + (cst 3 : K) * ((a1 K 2 * σ c) * (a2 K 5 * σ (σ d))) +
        (cst 4 : K) * ((a2 K 2 * σ (σ c)) * d) := Sab_formula σ c d

theorem comm_YAB (c d : K) :
    ⁅Y σ 2 c, Y σ 5 d⁆ = pinnedX TwistTag.D4.tag K theta (Sab σ c d) :=
  comm_fC (Y_memE σ 2 c) (Y_memE σ 5 d)

theorem comm_YBA (d c : K) :
    ⁅Y σ 5 d, Y σ 2 c⁆ = pinnedX TwistTag.D4.tag K theta (Sba σ d c) :=
  comm_fC (Y_memE σ 5 d) (Y_memE σ 2 c)

theorem sigma_fixed_of_comm (hσ3 : ∀ c, σ (σ (σ c)) = c) {x y : ModGL TwistTag.D4.tag K}
    {s : K} (hx : tw σ x = x) (hy : tw σ y = y) (h : ⁅x, y⁆ = pinnedX TwistTag.D4.tag K theta s) :
    σ s = s := by
  have h1 : tw σ ⁅x, y⁆ = ⁅x, y⁆ := by rw [map_commutatorElement, hx, hy]
  rw [h, tw_X σ isRoot_theta, rhoV_theta, eps_theta σ hσ3, one_mul] at h1
  exact pinnedX_injective _ _ _ h1

theorem Sab_fixed (hσ3 : ∀ c, σ (σ (σ c)) = c) (c d : K) : σ (Sab σ c d) = Sab σ c d :=
  sigma_fixed_of_comm σ hσ3 (Y_fixed hσ3 (Or.inl rfl) c) (Y_fixed hσ3 (Or.inr rfl) d) (comm_YAB σ c d)

theorem Sba_fixed (hσ3 : ∀ c, σ (σ (σ c)) = c) (d c : K) : σ (Sba σ d c) = Sba σ d c :=
  sigma_fixed_of_comm σ hσ3 (Y_fixed hσ3 (Or.inr rfl) d) (Y_fixed hσ3 (Or.inl rfl) c) (comm_YBA σ d c)

theorem a1_ne (m : Fin 8) : a1 K m ≠ 0 := by
  intro h
  have := (eps_spec K (isRoot_rad m)).1
  simp [a1] at h
  rw [h] at this; simp at this

theorem a2_ne (m : Fin 8) : a2 K m ≠ 0 := by
  have h1 : eps K (rad (rho m)) ≠ 0 := by
    intro h
    have := (eps_spec K (isRoot_rad (rho m))).1
    rw [h] at this; simp at this
  have h2 : eps K (rad m) ≠ 0 := a1_ne m
  exact mul_ne_zero h1 h2

theorem cst_ne (i : Fin 8) : (cst i : K) ≠ 0 := by
  rcases cst_unit i with h | h <;> rw [h] <;> simp

theorem Sab_nd (hne : σ ≠ RingHom.id K) (hσ3 : ∀ c, σ (σ (σ c)) = c) {c : K} (hc : c ≠ 0) :
    ∃ d, Sab σ c d ≠ 0 := by
  by_contra hall
  push Not at hall
  have h := ded3 σ hne hσ3 ((cst 4 : K) * (a2 K 2 * σ (σ c))) ((cst 2 : K) * (c * a1 K 5))
    ((cst 3 : K) * ((a1 K 2 * σ c) * a2 K 5)) (fun d => by
      have := hall d
      rw [Sab_eq] at this
      linear_combination this)
  have hσc : σ c ≠ 0 := by simpa using hc
  have hσσc : σ (σ c) ≠ 0 := by simpa using hc
  exact mul_ne_zero (cst_ne 4) (mul_ne_zero (a2_ne 2) hσσc) h.1

theorem Sba_nd (hne : σ ≠ RingHom.id K) (hσ3 : ∀ c, σ (σ (σ c)) = c) {d : K} (hd : d ≠ 0) :
    ∃ c, Sba σ d c ≠ 0 := by
  by_contra hall
  push Not at hall
  have h := ded3 σ hne hσ3 ((cst 6 : K) * (a1 K 5 * σ d)) ((cst 7 : K) * (a2 K 5 * σ (σ d)) * a1 K 2)
    ((cst 5 : K) * (d * a2 K 2)) (fun c => by
      have := hall c
      rw [Sba_formula] at this
      linear_combination this)
  have hσd : σ d ≠ 0 := by simpa using hd
  exact mul_ne_zero (cst_ne 6) (mul_ne_zero (a1_ne 5) hσd) h.1

end Forms

end D4Tw

end CFSG.Applications.LeanEval.FiveTransitive
