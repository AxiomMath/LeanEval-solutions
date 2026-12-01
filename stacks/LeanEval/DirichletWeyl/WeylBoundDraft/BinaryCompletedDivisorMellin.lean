module

public import LeanEval.DirichletWeyl.WeylBoundDraft.BinaryThetaMellinFourier
public import LeanEval.DirichletWeyl.WeylBoundDraft.BinaryThetaDivisorCoefficients

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.BinaryCompletedDivisorMellin
open Classical Complex MeasureTheory Set CuspFourierPhase
open BinaryThetaFEPair BinaryThetaDecay BinaryThetaFourierCoefficients

lemma coefficient_sub {f g : ℝ→ℂ} (hf : Continuous f) (hg : Continuous g) (n : ℤ) :
    UnitIntervalFourier.coeff (fun x=>f x-g x) n=
      UnitIntervalFourier.coeff f n-UnitIntervalFourier.coeff g n := by
  unfold UnitIntervalFourier.coeff
  simp_rw [mul_sub]
  exact integral_sub (((smooth (-n)).continuous.mul hf).integrableOn_Icc.mono_set Ico_subset_Icc_self)
    (((smooth (-n)).continuous.mul hg).integrableOn_Icc.mono_set Ico_subset_Icc_self)

lemma coefficient_const (c : ℂ) {n : ℤ} (hn : n≠0) :
    UnitIntervalFourier.coeff (fun _ : ℝ=>c) n=0 := by
  have he : (fun _ : ℝ=>c)=(fun x : ℝ=>c*phase 0 x) := by
    funext x
    simp [phase,frequency]
  rw [he,BinaryGaussianFourierMode.coefficient_const_mul,BinaryGaussianFourierMode.coefficient_phase,
    ite_eq_right hn,mul_zero]

variable (q : ℕ) [NeZero q]

/-- The actual theta tail has the same nonzero coefficient as the original theta. -/
lemma coefficient_tail (A : (Fin 2→Fin q)→ℂ)
    (hU : ∀c d b,BinaryThetaPartialPoisson.coefficient q A c (c*b+d)=
      BinaryThetaPartialPoisson.coefficient q A c d) {y t : ℝ} (hy : 0<y) (ht : 0<t)
    {n : ℤ} (hn : n≠0) :
    UnitIntervalFourier.coeff (fun x=>normalized q A (point y hy x) t-zeroTerm q A) n=
      ((t/(q:ℝ))/y:ℂ)^(-(1/2:ℂ))*BinaryThetaDivisorCoefficients.value q
        (BinaryThetaPartialPoisson.coefficient q A) y (t/q) n := by
  have hc : Continuous (fun x=>normalized q A (point y hy x) t) :=
    (BinaryThetaNormalizedBounds.continuous_spatial q A ht).comp
      (BinaryThetaMellinFourier.continuous_point hy)
  rw [coefficient_sub hc (g:=fun _=>zeroTerm q A) continuous_const,coefficient_const _ hn,sub_zero]
  have hq : 0<(q:ℝ) := by exact_mod_cast NeZero.pos q
  have h := BinaryThetaDivisorCoefficients.coefficient_theta q A hU (t:=t/(q:ℝ)) hy
    (div_pos ht hq) hn
  simpa only [normalized,Complex.ofReal_div,Complex.ofReal_natCast] using h

/-- The literal completed Fourier coefficient is its actual signed-divisor Mellin integral. -/
lemma coefficient_completed (A : (Fin 2→Fin q)→ℂ)
    (hU : ∀c d b,BinaryThetaPartialPoisson.coefficient q A c (c*b+d)=
      BinaryThetaPartialPoisson.coefficient q A c d) {y : ℝ} (hy : 0<y)
    {s : ℂ} (hs : 1<s.re) {n : ℤ} (hn : n≠0) :
    UnitIntervalFourier.coeff (fun x=>BinaryEpsteinContinuation.completed q A (point y hy x) s) n=
      ∫t : ℝ in Ioi 0,(t:ℂ)^(s-1)*(((t/(q:ℝ))/y:ℂ)^(-(1/2:ℂ))*
        BinaryThetaDivisorCoefficients.value q (BinaryThetaPartialPoisson.coefficient q A) y (t/q) n) := by
  rw [BinaryThetaMellinFourier.coefficient_completed q A hy hs]
  exact setIntegral_congr_fun measurableSet_Ioi fun t ht=>congrArg
    (fun w : ℂ=>(t:ℂ)^(s-1)*w) (coefficient_tail q A hU hy ht hn)

/-- Absolute integrability of the actual divisor Mellin sum follows from actual two-variable Fubini. -/
lemma integrable_divisor (A : (Fin 2→Fin q)→ℂ)
    (hU : ∀c d b,BinaryThetaPartialPoisson.coefficient q A c (c*b+d)=
      BinaryThetaPartialPoisson.coefficient q A c d) {y : ℝ} (hy : 0<y)
    {s : ℂ} (hs : 1<s.re) {n : ℤ} (hn : n≠0) :
    IntegrableOn (fun t : ℝ=>(t:ℂ)^(s-1)*(((t/(q:ℝ))/y:ℂ)^(-(1/2:ℂ))*
      BinaryThetaDivisorCoefficients.value q (BinaryThetaPartialPoisson.coefficient q A) y (t/q) n)) (Ioi 0) := by
  apply (BinaryThetaMellinFourier.integrable_product q A hy hs n).integral_prod_right.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [←coefficient_tail q A hU hy ht hn]
  unfold UnitIntervalFourier.coeff
  rw [←integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ico fun x hx=>by ring

end DirichletWeylBound.BinaryCompletedDivisorMellin
