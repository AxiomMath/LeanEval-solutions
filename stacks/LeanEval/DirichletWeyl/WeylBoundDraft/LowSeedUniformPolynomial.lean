module

public import LeanEval.DirichletWeyl.WeylBoundDraft.LowSeedSmallPolynomial
public import LeanEval.DirichletWeyl.WeylBoundDraft.LowSeedLargePolynomial
public import LeanEval.DirichletWeyl.WeylBoundDraft.LowTestSeedExponential

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.LowSeedUniformPolynomial
open MeasureTheory

/-- Uniform negative-height decay and a uniform positive-height bound for the actual profile. -/
theorem exists_profile_bounds : ∃ A B : ℝ, 0<A ∧ 0<B ∧ ∀ T : ℝ, ∀ hT : 1≤T,
    (∀ r : ℝ, r≤0 → ‖OriginalKLLowTest.profile T (lt_of_lt_of_le zero_lt_one hT) r‖ ≤
      A*T^5*Real.exp ((5/4)*r)) ∧
    (∀ r : ℝ, 0≤r → ‖OriginalKLLowTest.profile T (lt_of_lt_of_le zero_lt_one hT) r‖ ≤ B*T^5) := by
  obtain ⟨A,hA,hs⟩ := LowSeedSmallPolynomial.exists_bound
  obtain ⟨B,hB,hl⟩ := LowSeedLargePolynomial.exists_bound
  refine ⟨A*Real.exp (2*Real.pi)*(2*Real.pi)^(5/4:ℝ),B,by positivity,hB,?_⟩
  intro T hT
  constructor
  · intro r hr
    rw [LowTestSeedExponential.profile_eq_synthesis]
    have hx : 0<2*Real.pi*Real.exp r := by positivity
    have h := hs T hT (2*Real.pi*Real.exp r) hx
    have harg : 2*Real.pi*Real.exp r ≤ 2*Real.pi :=
      mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr hr)
    have hpow : T^4≤T^5 := pow_le_pow_right₀ hT (by norm_num)
    rw [Real.mul_rpow (by positivity) (Real.exp_pos r).le,←Real.exp_mul] at h
    calc
      _ ≤ A*T^4*Real.exp (2*Real.pi*Real.exp r)*((2*Real.pi)^(5/4:ℝ)*Real.exp (r*(5/4))) := h
      _ ≤ A*T^5*Real.exp (2*Real.pi)*((2*Real.pi)^(5/4:ℝ)*Real.exp (r*(5/4))) := by gcongr
      _ = _ := by rw [mul_comm r (5/4:ℝ)]; ring
  · intro r hr
    rw [LowTestSeedExponential.profile_eq_synthesis]
    have hx : 0<2*Real.pi*Real.exp r := by positivity
    have hx1 : 1≤2*Real.pi*Real.exp r := by
      have h := Real.one_le_exp_iff.mpr hr
      nlinarith [Real.pi_gt_three]
    have hp : (2*Real.pi*Real.exp r)^(-(1/2:ℝ))≤1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hx1 (by norm_num)
    exact (hl T hT _ hx).trans (mul_le_of_le_one_right (by positivity) hp)

/-- Polynomial control of both the envelope and a genuine integrable moment majorant. -/
theorem exists_majorant : ∃ C : ℝ, 0<C ∧ ∀ T : ℝ, ∀ hT : 1≤T,
    (∀ r : ℝ, ‖OriginalKLLowTest.profile T (lt_of_lt_of_le zero_lt_one hT) r‖ ≤
      C*T^5*Real.exp r) ∧
    (∀ r : ℝ, Real.exp (-r)*‖OriginalKLLowTest.profile T (lt_of_lt_of_le zero_lt_one hT) r‖ ≤
      C*T^5*Real.exp (-(1/4)*|r|)) := by
  obtain ⟨A,B,hA,hB,hb⟩ := exists_profile_bounds
  refine ⟨A+B,by positivity,?_⟩
  intro T hT
  obtain ⟨hs,hl⟩ := hb T hT
  have hT0 : 0<T := lt_of_lt_of_le zero_lt_one hT
  constructor
  · intro r
    by_cases hr : 0≤r
    · calc
        _ ≤ B*T^5 := hl r hr
        _ ≤ ((A+B)*T^5)*Real.exp r := by
          have he := Real.one_le_exp_iff.mpr hr
          have hAB : B*T^5≤(A+B)*T^5 := by gcongr; linarith
          exact hAB.trans (le_mul_of_one_le_right (by positivity) he)
    · calc
        _ ≤ A*T^5*Real.exp ((5/4)*r) := hs r (le_of_not_ge hr)
        _ ≤ (A+B)*T^5*Real.exp r := by gcongr <;> linarith
  · intro r
    by_cases hr : 0≤r
    · rw [abs_of_nonneg hr]
      calc
        _ ≤ Real.exp (-r)*(B*T^5) := mul_le_mul_of_nonneg_left (hl r hr) (Real.exp_pos _).le
        _ = B*T^5*Real.exp (-r) := by ring
        _ ≤ (A+B)*T^5*Real.exp (-(1/4)*r) := by gcongr <;> linarith
    · rw [abs_of_neg (lt_of_not_ge hr)]
      calc
        _ ≤ Real.exp (-r)*(A*T^5*Real.exp ((5/4)*r)) :=
          mul_le_mul_of_nonneg_left (hs r (le_of_not_ge hr)) (Real.exp_pos _).le
        _ = A*T^5*Real.exp (-(1/4)*(-r)) := by rw [mul_left_comm,←Real.exp_add]; congr 2 <;> ring
        _ ≤ _ := by gcongr; linarith

/-- The assigned uniform bound, with the explicit finite exponent five. -/
theorem bound : ∃ C : ℝ, 0<C ∧ ∀ T : ℝ, ∀ hT : 1≤T,
    (∀ r : ℝ, ‖OriginalKLLowTest.profile T (lt_of_lt_of_le zero_lt_one hT) r‖ ≤
      C*T^5*Real.exp r) ∧
    (∫ r : ℝ,Real.exp (-r)*‖OriginalKLLowTest.profile T (lt_of_lt_of_le zero_lt_one hT) r‖)≤C*T^5 := by
  obtain ⟨A,hA,hb⟩ := exists_majorant
  let J : ℝ := ∫ r : ℝ,Real.exp (-(1/4)*|r|)
  let C : ℝ := A*(|J|+1)
  have hC : 0<C := by dsimp [C]; positivity
  have hAC : A≤C := by dsimp [C]; nlinarith [abs_nonneg J]
  refine ⟨C,hC,?_⟩
  intro T hT
  have hT0 : 0<T := lt_of_lt_of_le zero_lt_one hT
  obtain ⟨he,hm⟩ := hb T hT
  constructor
  · intro r
    exact (he r).trans (by gcongr)
  · have hi := (ExponentialFourierMoment.integrable_exp_abs (by norm_num : (0:ℝ)<1/4)).const_mul (A*T^5)
    calc
      _ ≤ ∫ r : ℝ,(A*T^5)*Real.exp (-(1/4)*|r|) :=
        integral_mono (LowTestSeedExponential.integrable_moment T hT0) hi hm
      _ = A*T^5*J := by rw [integral_const_mul]
      _ ≤ C*T^5 := by
        have hJ : J≤|J|+1 := by linarith [le_abs_self J]
        dsimp [C]
        nlinarith [mul_le_mul_of_nonneg_left hJ (show 0≤A*T^5 by positivity)]

theorem exists_exponent : ∃ C : ℝ, 0<C ∧ ∃ B : ℕ, ∀ T : ℝ, ∀ hT : 1≤T,
    (∀ r : ℝ, ‖OriginalKLLowTest.profile T (lt_of_lt_of_le zero_lt_one hT) r‖ ≤
      C*T^B*Real.exp r) ∧
    (∫ r : ℝ,Real.exp (-r)*‖OriginalKLLowTest.profile T (lt_of_lt_of_le zero_lt_one hT) r‖)≤C*T^B := by
  obtain ⟨C,hC,hb⟩ := bound
  exact ⟨C,hC,5,hb⟩

end DirichletWeylBound.LowSeedUniformPolynomial
