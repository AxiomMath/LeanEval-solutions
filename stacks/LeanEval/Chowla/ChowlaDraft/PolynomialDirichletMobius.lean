import Mathlib
import LeanEval.Chowla.ChowlaDraft.MultiplicativeFourier
import LeanEval.Chowla.ChowlaDraft.SmallConductorTwist

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Möbius bounds from the Riemann hypothesis for Dirichlet L-functions

Defines the statements `PolynomialDirichletMobiusRH` and `PolynomialDirichletMobiusRHOn` (square-root cancellation for Möbius sums twisted by nonprincipal characters of small conductor) and states the resulting small-conductor Möbius bounds.
-/

section

namespace ChowlaAndTwinPrimeOverFqT
open Polynomial UniqueFactorizationMonoid
open scoped Polynomial BigOperators Classical
variable (F : Type*) [Field F] [Finite F]

/-- The basic function-field Dirichlet-L RH consequence needed in the small-conductor
branch. Existence of this input is a separate unproved deep obligation. -/
def PolynomialDirichletMobiusRH : Prop :=
  ∀ C : F[X], C.Monic → ∀ χ : MulChar (AdjoinRoot C) ℂ, χ≠1 → ∀ j : ℕ,
    ‖∑' f : MonicDegree F j, (moebius f.val : ℂ)*χ (AdjoinRoot.mk C f.val)‖ ≤
      (Nat.card F : ℝ)^((j : ℝ)/2) * ((j+C.natDegree-2).choose j : ℝ)

/-- The coefficient RH input restricted to an explicit admissible family of moduli. -/
def PolynomialDirichletMobiusRHOn (A : F[X] → Prop) : Prop :=
  ∀ C : F[X], C.Monic → A C → ∀ χ : MulChar (AdjoinRoot C) ℂ, χ≠1 → ∀ j : ℕ,
    ‖∑' f : MonicDegree F j, (moebius f.val : ℂ)*χ (AdjoinRoot.mk C f.val)‖ ≤
      (Nat.card F : ℝ)^((j : ℝ)/2) * ((j+C.natDegree-2).choose j : ℝ)

variable {F}

/-- Transport the explicit RH input to the original-modulus coprime sum, uniformly
before both moduli and the character. The conductor-size Fourier factor is included. -/
theorem nonprincipal_small_conductor_mobius_bound_on (A : F[X] → Prop)
    (hRH : PolynomialDirichletMobiusRHOn F A) (hq : 128≤(Nat.card F : ℝ))
    (θ : ℝ) (hθ : 0<θ) :
    ∃ K : ℝ, 0< K ∧ ∀ N : F[X], N≠0 → ∀ C : F[X], C.Monic → A C → ∀ d : ℕ,
      4*C.natDegree≤ d → 13*d≤14*N.natDegree →
      ∀ χ : MulChar (AdjoinRoot C) ℂ, χ≠1 →
      (Nat.card F : ℝ)^(C.natDegree : ℝ) *
        ‖∑' f : MonicDegree F d, if IsCoprime f.val N
          then (moebius f.val : ℂ)*χ (AdjoinRoot.mk C f.val) else 0‖ ≤
        K*(Nat.card F : ℝ)^((3/16+θ)*N.natDegree+25*(d : ℝ)/32) := by
  obtain ⟨K,hK,hb⟩ := small_conductor_twist_bound (F := F) hq θ hθ
  refine ⟨K,hK,fun N hN C hC hAC d hc hd χ hχ => ?_⟩
  let : FiniteDimensional F (AdjoinRoot C) := (AdjoinRoot.powerBasis hC.ne_zero).finite
  let : Finite (AdjoinRoot C) := Module.finite_of_finite F
  let := Fintype.ofFinite (AdjoinRoot C)
  exact hb N hN C.natDegree d hc hd (χ.toMonoidHom.comp (AdjoinRoot.mk C).toMonoidHom)
    (fun f _ => norm_mulChar_comp_le_one (AdjoinRoot.mk C).toMonoidHom χ f)
    (fun j _ => hRH C hC hAC χ hχ j)

/-- The original unrestricted interface is recovered by admitting every modulus. -/
theorem nonprincipal_small_conductor_mobius_bound
    (hRH : PolynomialDirichletMobiusRH F) (hq : 128≤(Nat.card F : ℝ))
    (θ : ℝ) (hθ : 0<θ) :
    ∃ K : ℝ, 0< K ∧ ∀ N : F[X], N≠0 → ∀ C : F[X], C.Monic → ∀ d : ℕ,
      4*C.natDegree≤ d → 13*d≤14*N.natDegree →
      ∀ χ : MulChar (AdjoinRoot C) ℂ, χ≠1 →
      (Nat.card F : ℝ)^(C.natDegree : ℝ) *
        ‖∑' f : MonicDegree F d, if IsCoprime f.val N
          then (moebius f.val : ℂ)*χ (AdjoinRoot.mk C f.val) else 0‖ ≤
        K*(Nat.card F : ℝ)^((3/16+θ)*N.natDegree+25*(d : ℝ)/32) := by
  obtain ⟨K,hK,hbound⟩ := nonprincipal_small_conductor_mobius_bound_on (fun _ : F[X] => True)
    (fun C hC _ => hRH C hC) hq θ hθ
  exact ⟨K,hK,fun N hN C hC => hbound N hN C hC trivial⟩

end ChowlaAndTwinPrimeOverFqT
