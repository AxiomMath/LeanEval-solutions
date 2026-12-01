module

public import LeanEval.DirichletWeyl.WeylBoundDraft.BinaryGaussianFourierMode

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.BinaryThetaFourierCoefficients
open Classical Complex MeasureTheory CuspFourierPhase BinaryPartialGaussianSeries

/-- Original upper-half-plane point with real coordinate x and positive height y. -/
def point (y : ℝ) (hy : 0<y) (x : ℝ) : UpperHalfPlane := ⟨⟨x,y⟩,hy⟩

variable (q : ℕ) [NeZero q]

lemma integrable_term (K : ZMod q→ZMod q→ℂ) (y t : ℝ) (p : ℤ × ℤ) (n : ℤ) :
    Integrable (fun x : ℝ=>phase (-n) x*term q K y t x p)
      (volume.restrict (Set.Ico 0 1)) := by
  have hc : Continuous (fun x : ℝ=>phase (-n) x*term q K y t x p) := by
    unfold term
    exact (CuspFourierPhase.smooth (-n)).continuous.mul (by fun_prop)
  exact hc.integrableOn_Icc.mono_set Set.Ico_subset_Icc_self

lemma integral_norm_term (K : ZMod q→ZMod q→ℂ) (y t : ℝ) (p : ℤ × ℤ) (n : ℤ) :
    (∫x in Set.Ico (0:ℝ) 1,‖phase (-n) x*term q K y t x p‖)=‖term q K y t 0 p‖ := by
  simp only [norm_mul,CuspFourierPhase.norm_phase,one_mul,BinaryPartialGaussianSeries.norm_term]
  simp

/-- The genuine unit-interval Fourier coefficient of the actual original theta function,
with all sum-integral exchanges justified by its two Gaussian directions. -/
lemma coefficient_theta (A : (Fin 2→Fin q)→ℂ)
    (hU : ∀ c d b,BinaryThetaPartialPoisson.coefficient q A c (c*b+d)=
      BinaryThetaPartialPoisson.coefficient q A c d) {y t : ℝ} (hy : 0<y) (ht : 0<t) (n : ℤ) :
    UnitIntervalFourier.coeff (fun x=>BinaryPeriodicTheta.theta q A (point y hy x) t) n=
      (t/y:ℂ)^(-(1/2:ℂ))*∑'p : ℤ × ℤ,if p.1*p.2=n*(q:ℤ) then
        term q (BinaryThetaPartialPoisson.coefficient q A) y t 0 p else 0 := by
  have he (x : ℝ) : BinaryPeriodicTheta.theta q A (point y hy x) t=
      (t/y:ℂ)^(-(1/2:ℂ))*∑'p : ℤ × ℤ,term q (BinaryThetaPartialPoisson.coefficient q A) y t x p :=
    BinaryPartialGaussianSeries.theta_eq q A (point y hy x) ht
  simp_rw [he]
  rw [BinaryGaussianFourierMode.coefficient_const_mul]
  congr 1
  unfold UnitIntervalFourier.coeff
  simp_rw [←tsum_mul_left]
  have hs : Summable (fun p : ℤ × ℤ=>∫x in Set.Ico (0:ℝ) 1,
      ‖phase (-n) x*term q (BinaryThetaPartialPoisson.coefficient q A) y t x p‖) := by
    simp only [integral_norm_term]
    exact summable_norm q _ hy ht 0
  rw [←(hasSum_integral_of_summable_integral_norm (fun p=>integrable_term q _ y t p n) hs).tsum_eq]
  exact tsum_congr (fun p=>BinaryGaussianFourierMode.coefficient_term q _ hU y t p n)

end DirichletWeylBound.BinaryThetaFourierCoefficients
