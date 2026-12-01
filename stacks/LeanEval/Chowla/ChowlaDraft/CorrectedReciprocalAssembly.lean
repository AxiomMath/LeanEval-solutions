import Mathlib
import LeanEval.Chowla.ChowlaDraft.ReciprocalConductorDescent
import LeanEval.Chowla.ChowlaDraft.ReciprocalExtendedExponents
import LeanEval.Chowla.ChowlaDraft.ReciprocalMobiusBound
import LeanEval.Chowla.ChowlaDraft.SmallConductorReciprocal

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

section

/-! Assembly of the corrected reciprocal bound from explicit analytic inputs. -/

namespace ChowlaAndTwinPrimeOverFqT
open Polynomial UniqueFactorizationMonoid
open scoped BigOperators Classical
noncomputable section
variable (F : Type*) [Field F] [Finite F]

/-- The remaining large-conductor estimate. Its constant precedes both polynomial
factors, the degree, and the primitive character. The complementary factor stays
in the support, and the corrected upper degree bound is a natural inequality. -/
def LargeConductorReciprocalBound : Prop :=
  ∀ θ : ℝ, 0 < θ → ∃ K : ℝ, 0 < K ∧
    ∀ C N : F[X], C.Monic → N.Monic → Squarefree C → Squarefree N → IsCoprime C N →
    ∀ d : ℕ, 6 * ((C*N).natDegree : ℝ) / 7 < (d : ℝ) →
      13*d ≤ 14*(C*N).natDegree → (d : ℝ)/4 < (C.natDegree : ℝ) →
    ∀ η : AddChar (AdjoinRoot C) ℂ, η.IsPrimitive →
      ‖∑' f : {f : MonicDegree F d // IsCoprime f.val (C*N)},
        (moebius f.val.val : ℂ) * η (Ring.inverse (AdjoinRoot.mk C f.val.val))‖ ≤
      K * (Nat.card F : ℝ)^((3/16+θ)*((C*N).natDegree : ℝ)+25*(d : ℝ)/32)

/-- The precise small-conductor input needed after squarefree conductor descent.
Only C is required squarefree; the original-modulus support is retained. -/
def SmallConductorReciprocalBound : Prop :=
  ∀ θ : ℝ, 0 < θ → ∃ K : ℝ, 0 < K ∧
    ∀ M : F[X], M ≠ 0 → ∀ C : F[X], C.Monic → Squarefree C →
      ∀ _hCM : C ∣ M, ∀ d : ℕ, 4*C.natDegree ≤ d → 13*d ≤ 14*M.natDegree →
      ∀ ψ : AddChar (AdjoinRoot M) ℂ, ∀ η : AddChar (AdjoinRoot C) ℂ,
      (∀ f : F[X], η (AdjoinRoot.mk C f) = ψ (AdjoinRoot.mk M f)) →
      ‖∑' f : {f : MonicDegree F d // IsCoprime f.val M},
        (moebius f.val.val : ℂ) * ψ (Ring.inverse (AdjoinRoot.mk M f.val.val))‖ ≤
      K * (Nat.card F : ℝ)^((3/16+θ)*(M.natDegree : ℝ)+25*(d : ℝ)/32)

variable {F}

/-- Triangle inequality and exact monic counting bound every reciprocal sum by q^d. -/
theorem norm_reciprocal_mobius_degree_sum_le_card {M : F[X]} (hM : M ≠ 0)
    (d : ℕ) (ψ : AddChar (AdjoinRoot M) ℂ) :
    ‖∑' f : {f : MonicDegree F d // IsCoprime f.val M},
      (moebius f.val.val : ℂ) * ψ (Ring.inverse (AdjoinRoot.mk M f.val.val))‖ ≤
      (Nat.card F : ℝ)^d := by
  let A := {f : MonicDegree F d // IsCoprime f.val M}
  let := Fintype.ofFinite A
  rw [tsum_fintype]
  calc
    _ ≤ ∑ _f : A, (1 : ℝ) := by
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro f _
      rw [norm_mul, norm_addChar_polynomial_quotient hM, mul_one]
      unfold moebius
      split_ifs <;> simp
    _ = (Nat.card A : ℝ) := by simp [Nat.card_eq_fintype_card]
    _ ≤ (Nat.card (MonicDegree F d) : ℝ) := by
      exact_mod_cast (Nat.card_le_card_of_injective
        (fun f : A => f.val) Subtype.val_injective)
    _ = _ := by rw [card_monic_natDegree, Nat.cast_pow]

/-- The low-degree branch already has the corrected reciprocal exponent with constant one. -/
theorem norm_reciprocal_mobius_degree_sum_le_trivial {M : F[X]} (hM : M ≠ 0)
    {d : ℕ} (hd : 7*d ≤ 6*M.natDegree) {θ : ℝ} (hθ : 0 ≤ θ)
    (ψ : AddChar (AdjoinRoot M) ℂ) :
    ‖∑' f : {f : MonicDegree F d // IsCoprime f.val M},
      (moebius f.val.val : ℂ) * ψ (Ring.inverse (AdjoinRoot.mk M f.val.val))‖ ≤
      (Nat.card F : ℝ)^((3/16+θ)*(M.natDegree : ℝ)+25*(d : ℝ)/32) := by
  have hq : (1 : ℝ) ≤ Nat.card F := by
    exact_mod_cast Nat.card_pos (α := F)
  apply (norm_reciprocal_mobius_degree_sum_le_card hM d ψ).trans
  rw [← Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_le hq
  have hdR : 7*(d : ℝ) ≤ 6*M.natDegree := by exact_mod_cast hd
  have hh := reciprocal_extended_trivial_range hdR
  nlinarith only [hh, mul_nonneg hθ (Nat.cast_nonneg M.natDegree : (0 : ℝ) ≤ M.natDegree)]

/-- Inverse-unit phases instantiate the small-conductor estimate, without
changing the original modulus or requiring its character to be primitive. -/
theorem small_conductor_reciprocal_bound_on (A : F[X] → Prop)
    (hRH : PolynomialDirichletMobiusRHOn F A) (hq : 128 ≤ (Nat.card F : ℝ))
    (θ : ℝ) (hθ : 0 < θ) :
    ∃ K : ℝ, 0 < K ∧ ∀ M : F[X], M ≠ 0 → ∀ C : F[X], C.Monic → A C →
      ∀ _hCM : C ∣ M, ∀ d : ℕ, 4*C.natDegree ≤ d → 13*d ≤ 14*M.natDegree →
      ∀ ψ : AddChar (AdjoinRoot M) ℂ, ∀ η : AddChar (AdjoinRoot C) ℂ,
      (∀ f : F[X], η (AdjoinRoot.mk C f) = ψ (AdjoinRoot.mk M f)) →
      ‖∑' f : {f : MonicDegree F d // IsCoprime f.val M},
        (moebius f.val.val : ℂ) * ψ (Ring.inverse (AdjoinRoot.mk M f.val.val))‖ ≤
      K * (Nat.card F : ℝ)^((3/16+θ)*(M.natDegree : ℝ)+25*(d : ℝ)/32) := by
  obtain ⟨K,hK,hbound⟩ := small_conductor_phase_bound_on A hRH hq θ hθ
  refine ⟨K,hK,fun M hM C hC hAC hCM d hc hd ψ η heval => ?_⟩
  have hphase := hbound M hM C hC hAC hCM d hc hd
    (fun u => η (↑(u⁻¹) : AdjoinRoot C)) (norm_addChar_unit_inverse_le_one hC.ne_zero η)
  convert hphase using 1
  congr 1
  apply tsum_congr
  intro f
  rw [← Ring.inverse_unit, polynomialUnitOfCoprimeDivisor_coe,
    addChar_divisor_factor_reciprocal hCM heval f.property]

/-- The original unrestricted small-reciprocal interface. -/
theorem small_conductor_reciprocal_bound
    (hRH : PolynomialDirichletMobiusRH F) (hq : 128 ≤ (Nat.card F : ℝ))
    (θ : ℝ) (hθ : 0 < θ) :
    ∃ K : ℝ, 0 < K ∧ ∀ M : F[X], M ≠ 0 → ∀ C : F[X], C.Monic →
      ∀ _hCM : C ∣ M, ∀ d : ℕ, 4*C.natDegree ≤ d → 13*d ≤ 14*M.natDegree →
      ∀ ψ : AddChar (AdjoinRoot M) ℂ, ∀ η : AddChar (AdjoinRoot C) ℂ,
      (∀ f : F[X], η (AdjoinRoot.mk C f) = ψ (AdjoinRoot.mk M f)) →
      ‖∑' f : {f : MonicDegree F d // IsCoprime f.val M},
        (moebius f.val.val : ℂ) * ψ (Ring.inverse (AdjoinRoot.mk M f.val.val))‖ ≤
      K * (Nat.card F : ℝ)^((3/16+θ)*(M.natDegree : ℝ)+25*(d : ℝ)/32) := by
  obtain ⟨K,hK,hbound⟩ := small_conductor_reciprocal_bound_on (fun _ : F[X] => True)
    (fun C hC _ => hRH C hC) hq θ hθ
  exact ⟨K,hK,fun M hM C hC => hbound M hM C hC trivial⟩

/-- RH for nonprincipal multiplicative twists and the explicit large-conductor
input imply the full corrected reciprocal estimate for every additive character. -/
theorem corrected_reciprocal_bound_of_small_and_large_conductor
    (hsmall : SmallConductorReciprocalBound F) (hlarge : LargeConductorReciprocalBound F) :
    CorrectedReciprocalMobiusBound F := by
  intro θ hθ
  obtain ⟨KS,hKS,hsmall⟩ := hsmall θ hθ
  obtain ⟨KL,hKL,hlargeθ⟩ := hlarge θ hθ
  refine ⟨1+KS+KL,by positivity,fun M hM hsM d hd ψ => ?_⟩
  have hq0 : (0 : ℝ) ≤ Nat.card F := Nat.cast_nonneg _
  have hT : 0 ≤ (Nat.card F : ℝ)^((3/16+θ)*(M.natDegree : ℝ)+25*(d : ℝ)/32) :=
    Real.rpow_nonneg hq0 _
  by_cases htrivial : 7*d ≤ 6*M.natDegree
  · have hb := norm_reciprocal_mobius_degree_sum_le_trivial hM.ne_zero htrivial hθ.le ψ
    calc
      _ ≤ 1 * (Nat.card F : ℝ)^((3/16+θ)*(M.natDegree : ℝ)+25*(d : ℝ)/32) := by
        simpa only [one_mul] using hb
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith : (1 : ℝ) ≤ 1+KS+KL) hT
  · obtain ⟨C,N,hC,hN,hsC,hsN,hprod,hcop,_hactual,_hdeg,η,hη,heval,_hrecip⟩ :=
      exists_squarefree_reciprocal_conductor hM hsM ψ
    have hCM : C ∣ M := hprod ▸ dvd_mul_right C N
    by_cases hsmallC : 4*C.natDegree ≤ d
    · exact (hsmall M hM.ne_zero C hC hsC hCM d hsmallC hd ψ η heval).trans
        (mul_le_mul_of_nonneg_right (by linarith : KS ≤ 1+KS+KL) hT)
    · have hlo : 6*(M.natDegree : ℝ)/7 < (d : ℝ) := by
        have hh : 6*(M.natDegree : ℝ) < 7*(d : ℝ) := by
          exact_mod_cast (lt_of_not_ge htrivial)
        linarith
      have hdc : (d : ℝ)/4 < (C.natDegree : ℝ) := by
        have hh : (d : ℝ) < 4*(C.natDegree : ℝ) := by
          exact_mod_cast (lt_of_not_ge hsmallC)
        linarith
      have hb := hlargeθ C N hC hN hsC hsN hcop d
        (by simpa only [hprod] using hlo) (by simpa only [hprod] using hd) hdc η hη
      rw [← reciprocal_mobius_degree_sum_descent_product hprod heval d] at hb
      have hb' :
          ‖∑' f : {f : MonicDegree F d // IsCoprime f.val M},
            (moebius f.val.val : ℂ) * ψ (Ring.inverse (AdjoinRoot.mk M f.val.val))‖ ≤
          KL * (Nat.card F : ℝ)^((3/16+θ)*(M.natDegree : ℝ)+25*(d : ℝ)/32) := by
        simpa only [hprod] using hb
      exact hb'.trans (mul_le_mul_of_nonneg_right (by linarith : KL ≤ 1+KS+KL) hT)

/-- Unrestricted Dirichlet RH specializes to the squarefree small-conductor input. -/
theorem corrected_reciprocal_bound_of_large_conductor
    (hRH : PolynomialDirichletMobiusRH F) (hlarge : LargeConductorReciprocalBound F)
    (hq : 128 ≤ (Nat.card F : ℝ)) : CorrectedReciprocalMobiusBound F := by
  apply corrected_reciprocal_bound_of_small_and_large_conductor ?_ hlarge
  intro θ hθ
  obtain ⟨K,hK,hbound⟩ := small_conductor_reciprocal_bound hRH hq θ hθ
  exact ⟨K,hK,fun M hM C hC _hsC => hbound M hM C hC⟩

end
end ChowlaAndTwinPrimeOverFqT
