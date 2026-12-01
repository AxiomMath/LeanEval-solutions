import Mathlib
import LeanEval.Chowla.ChowlaDraft.PolynomialDirichletMobius
import LeanEval.Chowla.ChowlaDraft.PolynomialMultiplicativeFourier
import LeanEval.Chowla.ChowlaDraft.PrincipalMobiusBound

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

section

/-!
# Small-conductor reciprocal bound

Reduction of the corrected reciprocal Möbius estimate for small conductors to a bounded-phase estimate on divisor quotients, retaining the original-modulus coprimality condition via the principal Fourier term.
-/

namespace ChowlaAndTwinPrimeOverFqT
open Polynomial UniqueFactorizationMonoid
open scoped Polynomial BigOperators Classical
variable {F : Type*} [Field F] [Finite F]

/-- The principal Fourier term is exactly the original-modulus Möbius coefficient. -/
theorem complex_coprime_moebius_degree_sum (M : F[X]) (d : ℕ) :
    (∑' f : {f : MonicDegree F d // IsCoprime f.val M}, (moebius f.val.val : ℂ)) =
      (principalMobiusDegreeSum M d : ℂ) := by
  have he := tsum_subtype {f : MonicDegree F d | IsCoprime f.val M}
    (fun f => (moebius f.val : ℂ))
  calc
    _ = ∑' f : MonicDegree F d, if IsCoprime f.val M then (moebius f.val : ℂ) else 0 := he
    _ = _ := by
      let := Fintype.ofFinite (MonicDegree F d)
      simp only [principalMobiusDegreeSum,tsum_fintype,Complex.ofReal_sum,
        apply_ite Complex.ofReal,Complex.ofReal_intCast,Complex.ofReal_zero]

/-- Every bounded phase on a small divisor quotient satisfies the corrected reciprocal
exponent, conditional only on the explicitly stated Dirichlet-L RH consequence. -/
theorem small_conductor_phase_bound_on (A : F[X] → Prop)
    (hRH : PolynomialDirichletMobiusRHOn F A) (hq : 128≤(Nat.card F : ℝ))
    (θ : ℝ) (hθ : 0<θ) :
    ∃ K : ℝ, 0< K ∧ ∀ M : F[X], M≠0 → ∀ C : F[X], C.Monic → A C → ∀ hCM : C∣M,
      ∀ d : ℕ, 4*C.natDegree≤ d → 13*d≤14*M.natDegree →
      ∀ phase : (AdjoinRoot C)ˣ → ℂ, (∀ u, ‖phase u‖≤1) →
      ‖∑' f : {f : MonicDegree F d // IsCoprime f.val M},
        (moebius f.val.val : ℂ)*phase (polynomialUnitOfCoprimeDivisor hCM f.property)‖ ≤
        K*(Nat.card F : ℝ)^((3/16+θ)*M.natDegree+25*(d : ℝ)/32) := by
  have hq1 : (1 : ℝ)≤ Nat.card F := by linarith
  have hq0 : (0 : ℝ)< Nat.card F := by linarith
  obtain ⟨AP,hAP,hprincipal⟩ := principalMobiusDegreeSum_le (F := F) (13*θ/27) (by positivity)
  obtain ⟨B,hB,hnonprincipal⟩ := nonprincipal_small_conductor_mobius_bound_on A hRH hq θ hθ
  refine ⟨AP+B,add_pos hAP hB,fun M hM C hC hAC hCM d hc hd phase hphase => ?_⟩
  let : FiniteDimensional F (AdjoinRoot C) := (AdjoinRoot.powerBasis hC.ne_zero).finite
  let : Finite (AdjoinRoot C) := Module.finite_of_finite F
  let := Fintype.ofFinite (AdjoinRoot C)
  let X := {f : MonicDegree F d // IsCoprime f.val M}
  let := Fintype.ofFinite X
  let T : ℝ := (Nat.card F : ℝ)^((3/16+θ)*M.natDegree+25*(d : ℝ)/32)
  let Q : ℝ := (Nat.card F : ℝ)^(C.natDegree : ℝ)
  have hQ : 0< Q := Real.rpow_pos_of_pos hq0 _
  have hdR : 13*(d : ℝ)≤14*M.natDegree := by exact_mod_cast hd
  have hn (χ : MulChar (AdjoinRoot C) ℂ) (hχ : χ≠1) :
      ‖∑ f : X, (moebius f.val.val : ℂ)*polynomialMulCharTwist C χ f.val.val‖ ≤ B*T/Q := by
    have he := tsum_subtype {f : MonicDegree F d | IsCoprime f.val M}
      (fun f => (moebius f.val : ℂ)*χ (AdjoinRoot.mk C f.val))
    change (∑' f : X, (moebius f.val.val : ℂ)*χ (AdjoinRoot.mk C f.val.val)) = _ at he
    rw [tsum_fintype] at he
    have hb := hnonprincipal M hM C hC hAC d hc hd χ hχ
    apply (le_div_iff₀ hQ).mpr
    rw [mul_comm]
    have h2 : ∑ f : X, (moebius f.val.val : ℂ)*polynomialMulCharTwist C χ f.val.val =
        ∑' f : MonicDegree F d, if IsCoprime f.val M then
          (moebius f.val : ℂ)*χ (AdjoinRoot.mk C f.val) else 0 := by
      simp only [polynomialMulCharTwist_apply]
      rw [he]
      refine tsum_congr (fun f => ?_)
      simp only [Set.indicator_apply, Set.mem_setOf_eq]
    rw [h2]
    exact hb
  have hp : ‖∑ f : X, (moebius f.val.val : ℂ)‖≤ AP*T := by
    have he := complex_coprime_moebius_degree_sum M d
    rw [tsum_fintype] at he
    rw [he,Complex.norm_real]
    apply (hprincipal M hM d).trans
    apply mul_le_mul_of_nonneg_left _ hAP.le
    apply Real.rpow_le_rpow_of_exponent_le hq1
    have hs := reciprocal_extended_loss_slack hθ.le hdR
    nlinarith only [hs, (show (0 : ℝ)≤ M.natDegree from Nat.cast_nonneg _),
      (show (0 : ℝ)≤ d from Nat.cast_nonneg _)]
  have hcard : ((Fintype.card (AdjoinRoot C)ˣ-1 : ℕ) : ℝ)≤ Q := by
    calc
      _ ≤ (Fintype.card (AdjoinRoot C)ˣ : ℝ) := by exact_mod_cast Nat.sub_le _ _
      _ ≤ (Fintype.card (AdjoinRoot C) : ℝ) := by
        exact_mod_cast Fintype.card_le_of_injective Units.val Units.val_injective
      _ = Q := by
        have he : Nat.card (AdjoinRoot C)=Nat.card F^C.natDegree := by
          change (Ideal.span {C}).cardQuot=Nat.card F^C.natDegree
          exact cardQuot_span_eq_pow_natDegree hC.ne_zero
        dsimp [Q]
        rw [←Nat.card_eq_fintype_card,he,Nat.cast_pow,Real.rpow_natCast]
  have he := norm_polynomial_phase_fourier_le_principal hCM
    (fun f : X => f.val.val) (fun f => f.property)
    (fun f => (moebius f.val.val : ℂ)) hphase hn
  rw [tsum_fintype]
  calc
    _ ≤ ‖∑ f : X, (moebius f.val.val : ℂ)‖+
        ((Fintype.card (AdjoinRoot C)ˣ-1 : ℕ) : ℝ)*(B*T/Q) := he
    _ ≤ AP*T+Q*(B*T/Q) := add_le_add hp (mul_le_mul_of_nonneg_right hcard (by positivity))
    _ = (AP+B)*T := by field_simp [ne_of_gt hQ]

/-- The unrestricted bounded-phase interface remains available. -/
theorem small_conductor_phase_bound
    (hRH : PolynomialDirichletMobiusRH F) (hq : 128≤(Nat.card F : ℝ))
    (θ : ℝ) (hθ : 0<θ) :
    ∃ K : ℝ, 0< K ∧ ∀ M : F[X], M≠0 → ∀ C : F[X], C.Monic → ∀ hCM : C∣M,
      ∀ d : ℕ, 4*C.natDegree≤ d → 13*d≤14*M.natDegree →
      ∀ phase : (AdjoinRoot C)ˣ → ℂ, (∀ u, ‖phase u‖≤1) →
      ‖∑' f : {f : MonicDegree F d // IsCoprime f.val M},
        (moebius f.val.val : ℂ)*phase (polynomialUnitOfCoprimeDivisor hCM f.property)‖ ≤
        K*(Nat.card F : ℝ)^((3/16+θ)*M.natDegree+25*(d : ℝ)/32) := by
  obtain ⟨K,hK,hbound⟩ := small_conductor_phase_bound_on (fun _ : F[X] => True)
    (fun C hC _ => hRH C hC) hq θ hθ
  exact ⟨K,hK,fun M hM C hC => hbound M hM C hC trivial⟩

end ChowlaAndTwinPrimeOverFqT
