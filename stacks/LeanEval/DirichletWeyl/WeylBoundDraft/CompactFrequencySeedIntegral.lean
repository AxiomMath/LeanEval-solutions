module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspCompactFrequency

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.CompactFrequencySeedIntegral
open Complex MeasureTheory CompactSmoothL2Tests
open scoped FourierTransform

/-- The genuine inverse angular Fourier seed, with its exact original 1/(2pi) normalization. -/
lemma seed_eq (a : space) (u : ℝ) :
    AllCuspCompactFrequency.seed a u=(2*Real.pi:ℂ)⁻¹*
      ∫ v : ℝ,a.val v*Complex.exp (Complex.I*(v:ℂ)*u) := by
  unfold AllCuspCompactFrequency.seed
  rw [SchwartzMap.fourierInv_coe,Real.fourierInv_eq']
  have he : (∫ v : ℝ,Complex.exp ((↑(2*Real.pi*inner ℝ v u))*Complex.I) •
      (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ AllCuspCompactFrequency.dilation (AllCuspWeightedCompactGram.schwartz a)) v)=
      ∫ v : ℝ,a.val ((2*Real.pi)*v)*Complex.exp (Complex.I*(((2*Real.pi)*v:ℝ):ℂ)*u) := by
    apply integral_congr_ae
    filter_upwards [] with v
    change Complex.exp ((↑(2*Real.pi*inner ℝ v u))*Complex.I)*a.val ((2*Real.pi)*v)=_
    rw [mul_comm]
    congr 1
    congr 1
    simp only [RCLike.inner_apply,conj_trivial]
    push_cast
    ring
  rw [he]
  have h := Measure.integral_comp_mul_left (fun v : ℝ=>a.val v*Complex.exp (Complex.I*(v:ℂ)*u)) (2*Real.pi)
  rw [abs_of_pos (inv_pos.mpr (by positivity : (0:ℝ)<2*Real.pi)),Complex.real_smul] at h
  simpa only [Complex.ofReal_inv,Complex.ofReal_mul,Complex.ofReal_ofNat] using h

end DirichletWeylBound.CompactFrequencySeedIntegral
