module

public import LeanEval.FiveTransitive.E6TwRad7

public section

namespace CFSG.Applications.LeanEval.FiveTransitive

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley

attribute [local instance] commutatorElement

namespace E6Tw

/-- the 8 `ρ`-fixed radical roots -/
@[expose] def rootF : Fin 8 → Fin 20 := ![0, 1, 5, 7, 12, 14, 18, 19]
/-- bases of the 6 `ρ`-orbits of size 2 -/
@[expose] def rootO : Fin 6 → Fin 20 := ![2, 3, 6, 17, 16, 13]
@[expose] def parF : Fin 8 → Fin 8 := ![7, 6, 5, 4, 3, 2, 1, 0]
@[expose] def parO : Fin 6 → Fin 6 := ![3, 4, 5, 0, 1, 2]

theorem rF_rho : ∀ j, rho (rootF j) = rootF j := by decide
theorem rF_par : ∀ j, par (rootF j) = rootF (parF j) := by decide
theorem rF_inj : Function.Injective rootF := by decide
theorem parF_parF : ∀ j, parF (parF j) = j := by decide
theorem rO_ok : ∀ o, OrbOK (rootO o) := by decide
theorem rO_par : ∀ o, par (rootO o) = rootO (parO o) := by decide
theorem parO_parO : ∀ o, parO (parO o) = o := by decide
theorem rO_inj : Function.Injective rootO := by decide

theorem cross_FO : ∀ j o, rootO o ≠ par (rootF j) ∧ rho (rootO o) ≠ par (rootF j) := by decide
theorem cross_OF : ∀ o j, rootF j ≠ par (rootO o) ∧ rootF j ≠ par (rho (rootO o)) := by decide
theorem cross_OO : ∀ o p, p ≠ parO o →
    rootO p ≠ par (rootO o) ∧ rootO p ≠ par (rho (rootO o)) ∧
      rho (rootO p) ≠ par (rootO o) ∧ rho (rootO p) ≠ par (rho (rootO o)) := by decide

/-- the index set -/
abbrev I : Type := Fin 8 ⊕ Fin 6

@[expose] def parI : I → I
  | .inl j => .inl (parF j)
  | .inr o => .inr (parO o)

theorem parI_parI : ∀ i, parI (parI i) = i := by
  rintro (j | o)
  · simp [parI, parF_parF]
  · simp [parI, parO_parO]

section Commute

variable {K : Type} [Field K] (σ : K →+* K)

theorem commute_Y_Y_gen {a b : Fin 20} (h1 : b ≠ par a) (h2 : b ≠ par (rho a))
    (h3 : rho b ≠ par a) (h4 : rho b ≠ par (rho a)) (c d : K) :
    Commute (Y σ a c) (Y σ b d) := by
  unfold Y
  exact ((X_comm h1 _ _).mul_right (X_comm h3 _ _)).mul_left
    ((X_comm h2 _ _).mul_right (X_comm h4 _ _)) |>.symm.symm

theorem commute_X_Y_gen {r a : Fin 20} (h1 : a ≠ par r) (h2 : rho a ≠ par r) (x c : K) :
    Commute (X r x) (Y σ a c) := by
  unfold Y
  exact (X_comm h1 _ _).mul_right (X_comm h2 _ _)

theorem commute_Y_theta_E6 (a : Fin 20) (c d : K) :
    Commute (Y σ a c) (pinnedX TwistTag.E6.tag K theta d) :=
  (commute_pinnedX_rad_theta_E6 a _ _).mul_left (commute_pinnedX_rad_theta_E6 (rho a) _ _)

end Commute

end E6Tw

end CFSG.Applications.LeanEval.FiveTransitive
