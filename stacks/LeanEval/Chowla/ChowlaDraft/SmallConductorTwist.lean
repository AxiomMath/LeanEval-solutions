import Mathlib
import LeanEval.Chowla.ChowlaDraft.ReciprocalExtendedExponents
import LeanEval.Chowla.ChowlaDraft.SupportedMobiusTwist

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

section

/-!
# Small-conductor Möbius twists

Möbius sums twisted by characters of small conductor: a common binomial/RH envelope across smaller degrees, and the nonprincipal small-conductor bound including the full `q^c` Fourier loss from removing the coprimality condition.
-/

namespace ChowlaAndTwinPrimeOverFqT
open Polynomial UniqueFactorizationMonoid
open scoped Polynomial BigOperators Classical
variable {F : Type*} [Field F] [Finite F]

omit [Finite F] in
/-- The basic RH/binomial input has a common envelope in all smaller degrees.
This theorem only uses the explicitly supplied coefficient estimates. -/
theorem mobius_twist_binomial_envelope {q : ℝ} (hq : 1≤ q)
    (χ : F[X] →* ℂ) (c d : ℕ)
    (hRH : ∀ j≤ d, ‖∑' f : MonicDegree F j, (moebius f.val : ℂ)*χ f.val‖ ≤
      q^((j : ℝ)/2) * ((j+c-2).choose j : ℝ)) :
    ∀ j≤ d, ‖∑' f : MonicDegree F j, (moebius f.val : ℂ)*χ f.val‖ ≤
      q^((d : ℝ)/2)*(2 : ℝ)^((d : ℝ)+c) := by
  intro j hj
  apply (hRH j hj).trans
  have hchoose : ((j+c-2).choose j : ℝ) ≤ (2 : ℝ)^((d : ℝ)+c) := by
    calc
      _ ≤ (2 : ℝ)^(j+c-2) := by exact_mod_cast Nat.choose_le_two_pow (j+c-2) j
      _ ≤ (2 : ℝ)^(d+c) := pow_le_pow_right₀ (by norm_num) (by omega)
      _ = _ := by rw [← Real.rpow_natCast, Nat.cast_add]
  exact mul_le_mul (Real.rpow_le_rpow_of_exponent_le hq (by exact_mod_cast (div_le_div_of_nonneg_right (show (j : ℝ)≤ d by exact_mod_cast hj) (by norm_num : (0 : ℝ)≤2))))
    hchoose (Nat.cast_nonneg _) (Real.rpow_nonneg (by linarith) _)

/-- The nonprincipal small-conductor branch, including the full q^c Fourier loss.
Coprimality is retained with the original modulus N throughout.
The RH estimates and bounded multiplicative character remain explicit hypotheses. -/
theorem small_conductor_twist_bound (hq : 128≤(Nat.card F : ℝ)) (θ : ℝ) (hθ : 0<θ) :
    ∃ K : ℝ, 0< K ∧ ∀ N : F[X], N≠0 → ∀ c d : ℕ,
      4*c≤ d → 13*d≤14*N.natDegree → ∀ χ : F[X] →* ℂ,
      (∀ f : F[X], f.Monic → ‖χ f‖≤1) →
      (∀ j≤ d, ‖∑' f : MonicDegree F j, (moebius f.val : ℂ)*χ f.val‖ ≤
        (Nat.card F : ℝ)^((j : ℝ)/2)*((j+c-2).choose j : ℝ)) →
      (Nat.card F : ℝ)^(c : ℝ) *
        ‖∑' f : MonicDegree F d,
          if IsCoprime f.val N then (moebius f.val : ℂ)*χ f.val else 0‖ ≤
        K*(Nat.card F : ℝ)^((3/16+θ)*N.natDegree+25*(d : ℝ)/32) := by
  have hq1 : (1 : ℝ)≤ Nat.card F := by linarith
  have hq0 : (0 : ℝ)< Nat.card F := by linarith
  obtain ⟨K,hK,hb⟩ := norm_coprime_moebius_twist_le (F := F) (13*θ/27) (by positivity)
  refine ⟨K,hK,fun N hN c d hc hd χ hχ hRH => ?_⟩
  have hcR : 4*(c : ℝ)≤ d := by exact_mod_cast hc
  have hdR : 13*(d : ℝ)≤14*N.natDegree := by exact_mod_cast hd
  have hbase := hb N hN d χ hχ
    ((Nat.card F : ℝ)^((d : ℝ)/2)*(2 : ℝ)^((d : ℝ)+c)) (by positivity)
    (mobius_twist_binomial_envelope hq1 χ c d hRH)
  have hnum : (Nat.card F : ℝ)^(c : ℝ) *
      ((Nat.card F : ℝ)^((d : ℝ)/2)*(2 : ℝ)^((d : ℝ)+c)) ≤
      (Nat.card F : ℝ)^(3*N.natDegree/16+25*(d : ℝ)/32) := by
    calc
      _ = (Nat.card F : ℝ)^((c : ℝ)+(d : ℝ)/2)*(2 : ℝ)^((d : ℝ)+c) := by
        rw [← mul_assoc, ← Real.rpow_add hq0]
      _ ≤ (Nat.card F : ℝ)^(3*(d : ℝ)/4)*(2 : ℝ)^(5*(d : ℝ)/4) := by
        apply mul_le_mul
        · exact Real.rpow_le_rpow_of_exponent_le hq1 (by linarith)
        · exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        · positivity
        · positivity
      _ ≤ _ := reciprocal_small_conductor_rpow hq (Nat.cast_nonneg d) hdR
  calc
    _ ≤ (Nat.card F : ℝ)^(c : ℝ) *
        (K*(Nat.card F : ℝ)^((13*θ/27)*((N.natDegree : ℝ)+d)) *
          ((Nat.card F : ℝ)^((d : ℝ)/2)*(2 : ℝ)^((d : ℝ)+c))) :=
      mul_le_mul_of_nonneg_left hbase (by positivity)
    _ = K*((Nat.card F : ℝ)^((13*θ/27)*((N.natDegree : ℝ)+d))*
        ((Nat.card F : ℝ)^(c : ℝ)*
          ((Nat.card F : ℝ)^((d : ℝ)/2)*(2 : ℝ)^((d : ℝ)+c)))) := by ring
    _ ≤ K*((Nat.card F : ℝ)^((13*θ/27)*((N.natDegree : ℝ)+d))*
        (Nat.card F : ℝ)^(3*N.natDegree/16+25*(d : ℝ)/32)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hnum (by positivity)) hK.le
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (reciprocal_extended_rpow_loss hq1 hθ.le hdR le_rfl) hK.le

end ChowlaAndTwinPrimeOverFqT
