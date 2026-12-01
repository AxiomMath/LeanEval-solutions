module

public import LeanEval.FiveTransitive.D4TwRad10

public section

namespace CFSG.Applications.LeanEval.FiveTransitive

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley

attribute [local instance] commutatorElement

namespace D4Tw

section Final

variable {K : Type} [Field K] [Fintype K] (σ : K →+* K) (hσ3 : ∀ c, σ (σ (σ c)) = c)
include hσ3

theorem comm_xT (i : Fin 4) (a : VT σ i) (c : VT σ (par4 i)) :
    ⁅(xT σ hσ3 i (Multiplicative.ofAdd a) : G σ), (xT σ hσ3 (par4 i) (Multiplicative.ofAdd c) : G σ)⁆ =
      zG σ hσ3 (Multiplicative.ofAdd (bT σ hσ3 i a c)) := by
  have key0 : ∀ x y : F0 σ, (((cst 0 : ℤ) : K) * (x : K)) * (y : K) =
      ((((cst 0 : ℤ) : F0 σ) * (x * y) : F0 σ) : K) := by
    intro x y; push_cast; ring
  have key1 : ∀ x y : F0 σ, (((cst 1 : ℤ) : K) * (x : K)) * (y : K) =
      ((((cst 1 : ℤ) : F0 σ) * (x * y) : F0 σ) : K) := by
    intro x y; push_cast; ring
  apply Subtype.ext
  match i, a, c with
  | 0, a, c =>
    have h := comm_pinnedX_rad_par (R := K) 0 ((show F0 σ from a) : K) ((show F0 σ from c) : K)
    refine h.trans ?_
    change _ = pinnedX TwistTag.D4.tag K theta (((((cst 0 : ℤ) : F0 σ) * ((show F0 σ from a) *
      (show F0 σ from c)) : F0 σ)) : K)
    congr 1
    exact key0 _ _
  | 1, a, c =>
    have h := comm_pinnedX_rad_par (R := K) 1 ((show F0 σ from a) : K) ((show F0 σ from c) : K)
    refine h.trans ?_
    change _ = pinnedX TwistTag.D4.tag K theta (((((cst 1 : ℤ) : F0 σ) * ((show F0 σ from a) *
      (show F0 σ from c)) : F0 σ)) : K)
    congr 1
    exact key1 _ _
  | 2, a, c =>
    exact comm_YAB σ (show K from a) (show K from c)
  | 3, a, c =>
    exact comm_YBA σ (show K from a) (show K from c)

omit hσ3 in
theorem commute_X_Y {i m : Fin 8} (hm : m = 2 ∨ m = 5) (h0 : m ≠ par i) (h1 : rho m ≠ par i)
    (h2 : rho (rho m) ≠ par i) (a c : K) : Commute (X i a) (Y σ m c) := by
  unfold Y
  exact ((X_comm h0 _ _).mul_right (X_comm h1 _ _)).mul_right (X_comm h2 _ _)

omit hσ3 in
theorem commute_Y_Y {m : Fin 8} (hm : m = 2 ∨ m = 5) (a c : K) : Commute (Y σ m a) (Y σ m c) := by
  show _ * _ = _ * _
  rw [← Y_add hm, ← Y_add hm, add_comm]

theorem comm_xT_ne (i j : Fin 4) (h : j ≠ par4 i) (a : VT σ i) (c : VT σ j) :
    ⁅(xT σ hσ3 i (Multiplicative.ofAdd a) : G σ), (xT σ hσ3 j (Multiplicative.ofAdd c) : G σ)⁆ = 1 := by
  refine commutatorElement_eq_one_iff_commute.2 (commute_G σ ?_)
  match i, j, h, a, c with
  | 0, 0, _, a, c =>
    exact commute_pinnedX_rad (R := K) (i := 0) (j := 0) (by decide) _ _
  | 0, 1, h, _, _ => exact absurd rfl h
  | 1, 0, h, _, _ => exact absurd rfl h
  | 1, 1, _, a, c =>
    exact commute_pinnedX_rad (R := K) (i := 1) (j := 1) (by decide) _ _
  | 0, 2, _, a, c => exact commute_X_Y σ (i := 0) (Or.inl rfl) (by decide) (by decide) (by decide) _ _
  | 0, 3, _, a, c => exact commute_X_Y σ (i := 0) (Or.inr rfl) (by decide) (by decide) (by decide) _ _
  | 1, 2, _, a, c => exact commute_X_Y σ (i := 1) (Or.inl rfl) (by decide) (by decide) (by decide) _ _
  | 1, 3, _, a, c => exact commute_X_Y σ (i := 1) (Or.inr rfl) (by decide) (by decide) (by decide) _ _
  | 2, 0, _, a, c => exact (commute_X_Y σ (i := 0) (Or.inl rfl) (by decide) (by decide) (by decide) _ _).symm
  | 3, 0, _, a, c => exact (commute_X_Y σ (i := 0) (Or.inr rfl) (by decide) (by decide) (by decide) _ _).symm
  | 2, 1, _, a, c => exact (commute_X_Y σ (i := 1) (Or.inl rfl) (by decide) (by decide) (by decide) _ _).symm
  | 3, 1, _, a, c => exact (commute_X_Y σ (i := 1) (Or.inr rfl) (by decide) (by decide) (by decide) _ _).symm
  | 2, 2, _, a, c => exact commute_Y_Y σ (m := 2) (Or.inl rfl) _ _
  | 3, 3, _, a, c => exact commute_Y_Y σ (m := 5) (Or.inr rfl) _ _
  | 2, 3, h, _, _ => exact absurd rfl h
  | 3, 2, h, _, _ => exact absurd rfl h

end Final

end D4Tw

end CFSG.Applications.LeanEval.FiveTransitive
