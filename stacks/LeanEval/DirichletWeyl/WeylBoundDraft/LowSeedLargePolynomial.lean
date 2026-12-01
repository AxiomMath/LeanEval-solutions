module

public import LeanEval.DirichletWeyl.WeylBoundDraft.LowSeedPacketStrip
public import LeanEval.DirichletWeyl.WeylBoundDraft.PolynomialGaussianMoment
public import LeanEval.DirichletWeyl.WeylBoundDraft.KLWholelineIConnection
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalKLLowTest
public import LeanEval.DirichletWeyl.WeylBoundDraft.BesselKOrderDecay

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.LowSeedLargePolynomial
open Complex MeasureTheory

lemma cosh_exp_cancel (t : ℝ) :
    Real.sqrt (Real.cosh (Real.pi*t))*Real.exp (-Real.pi*|t|/2)≤1 := by
  have he : Real.cosh (Real.pi*t)≤Real.exp (Real.pi*|t|) := by
    rw [Real.cosh_eq]
    have h1 : Real.exp (Real.pi*t)≤Real.exp (Real.pi*|t|) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_abs_self t) Real.pi_pos.le)
    have h2 : Real.exp (-(Real.pi*t))≤Real.exp (Real.pi*|t|) :=
      Real.exp_le_exp.mpr (by nlinarith [neg_le_abs t,Real.pi_pos])
    linarith
  have hs : Real.sqrt (Real.cosh (Real.pi*t))≤Real.exp (Real.pi*|t|/2) := by
    apply Real.sqrt_le_iff.mpr ⟨(Real.exp_pos _).le,?_⟩
    rw [←Real.exp_nat_mul]
    convert he using 1
    congr 1
    ring
  calc
    _ ≤ Real.exp (Real.pi*|t|/2)*Real.exp (-Real.pi*|t|/2) :=
      mul_le_mul_of_nonneg_right hs (Real.exp_pos _).le
    _ = 1 := by rw [←Real.exp_add]; convert Real.exp_zero using 2 <;> ring

lemma abs_sinh_le (t : ℝ) : |Real.sinh (Real.pi*t)|≤Real.cosh (Real.pi*t) := by
  nlinarith [Real.cosh_sq_sub_sinh_sq (Real.pi*t),sq_abs (Real.sinh (Real.pi*t)),
    Real.cosh_pos (Real.pi*t),abs_nonneg (Real.sinh (Real.pi*t))]

/-- Genuine K order decay cancels the spectral exponential growth. -/
theorem exists_integrand_bound : ∃ C : ℝ, 0<C ∧ ∀ T : ℝ, 1≤T →
    ∀ x : ℝ, 0<x → ∀ t : ℝ,
    ‖LowTestSquareRootPacket.packet T (t:ℂ)*(t:ℂ)*(Real.sinh (Real.pi*t):ℂ)*BesselK.K (I*t) x‖ ≤
      C/T*x^(-(1/2:ℝ))*PolynomialGaussianMoment.weight T 5 t := by
  obtain ⟨A,hA,hb⟩ := LowSeedPacketStrip.exists_packet_bound
  refine ⟨A*(Real.exp 1*Real.sqrt Real.pi),by positivity,?_⟩
  intro T hT x hx t
  have hTp : 0<T := lt_of_lt_of_le zero_lt_one hT
  have hp := hb T hT (t:ℂ) (by norm_num)
  simp only [ofReal_re] at hp
  have hK := BesselKOrderDecay.norm_K_imaginary_le t hx
  have hH : (1+|t|)^(1/2:ℝ)≤1+|t| := by
    simpa using Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right (abs_nonneg t)) (show (1/2:ℝ)≤1 by norm_num)
  have hcpos : 0<Real.sqrt (Real.cosh (Real.pi*t)) := Real.sqrt_pos.mpr (Real.cosh_pos _)
  rw [norm_mul,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_real,Real.norm_eq_abs]
  calc
    _ ≤ (A/T*(1+|t|)^3*Real.exp (-t^2/(2*T^2))/Real.sqrt (Real.cosh (Real.pi*t)))*
        (1+|t|)*Real.cosh (Real.pi*t)*
        ((Real.exp 1*Real.sqrt Real.pi)*x^(-(1/2:ℝ))*(1+|t|)*Real.exp (-Real.pi*|t|/2)) := by
      exact mul_le_mul
        (mul_le_mul (mul_le_mul hp (by linarith : |t|≤1+|t|) (abs_nonneg _) (by positivity))
          (abs_sinh_le t) (abs_nonneg _) (by positivity))
        (hK.trans (by gcongr)) (norm_nonneg _) (by positivity)
    _ = (A*(Real.exp 1*Real.sqrt Real.pi)/T*x^(-(1/2:ℝ))*PolynomialGaussianMoment.weight T 5 t)*
        (Real.sqrt (Real.cosh (Real.pi*t))*Real.exp (-Real.pi*|t|/2)) := by
      unfold PolynomialGaussianMoment.weight
      have hs := Real.sq_sqrt (Real.cosh_pos (Real.pi*t)).le
      field_simp
      nlinarith [Real.sq_sqrt (Real.cosh_pos (t*Real.pi)).le]
    _ ≤ _ := mul_le_of_le_one_right (by unfold PolynomialGaussianMoment.weight; positivity) (cosh_exp_cancel t)

/-- Uniform polynomial large-axis bound of the original synthesis. -/
theorem exists_bound : ∃ C : ℝ, 0<C ∧ ∀ T : ℝ, 1≤T → ∀ x : ℝ, 0<x →
    ‖KLCompactIsometry.synthesis (fun t : ℝ => LowTestSquareRootPacket.packet T (t:ℂ)) x‖ ≤
      C*T^5*x^(-(1/2:ℝ)) := by
  obtain ⟨A,hA,hb⟩ := exists_integrand_bound
  obtain ⟨B,hB,hg⟩ := PolynomialGaussianMoment.exists_uniform_bound 5
  refine ⟨A*B/Real.pi^2,by positivity,?_⟩
  intro T hT x hx
  have hTp : 0<T := lt_of_lt_of_le zero_lt_one hT
  rw [KLWholelineIConnection.synthesis_eq_wholeline _ (OriginalKLLowTest.packet_even T)
    (LowTestSchwartzPacket.weightedProfile T hTp) (OriginalKLLowTest.weighted_eq T hTp) hx,norm_mul]
  have hn : ‖(1/Real.pi^2:ℂ)‖=(1/Real.pi^2:ℝ) := by simp
  rw [hn]
  have hi := (PolynomialGaussianMoment.integrable_weight hTp 5).const_mul (A/T*x^(-(1/2:ℝ)))
  have hh := norm_integral_le_of_norm_le hi (Filter.Eventually.of_forall (hb T hT x hx))
  rw [integral_const_mul] at hh
  calc
    _ ≤ (1/Real.pi^2)*((A/T*x^(-(1/2:ℝ)))*(∫ t : ℝ,PolynomialGaussianMoment.weight T 5 t)) :=
      mul_le_mul_of_nonneg_left hh (by positivity)
    _ ≤ (1/Real.pi^2)*((A/T*x^(-(1/2:ℝ)))*(B*T^(5+1))) := by gcongr; exact hg T hT
    _ = _ := by field_simp

end DirichletWeylBound.LowSeedLargePolynomial
