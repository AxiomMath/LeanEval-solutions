module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortTest
public import LeanEval.DirichletWeyl.WeylBoundDraft.LowTestExceptionalPacket
public import LeanEval.DirichletWeyl.WeylBoundDraft.CoshSqrtRightPlane

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AdmissibleShortRoot
open Complex Set LowTestGammaProduct

lemma shifted_im {Δ : ℝ} (hΔ : 1≤Δ) (T : ℝ) {z : ℂ} (hz : z∈strip) :
    |((z-(T:ℂ))/(Δ:ℂ)).im|<Real.pi/2 := by
  have hΔ0 : 0<Δ := by linarith
  simp only [Complex.div_ofReal_im,Complex.sub_im,Complex.ofReal_im,sub_zero]
  rw [abs_div,abs_of_pos hΔ0]
  have hle : |z.im|/Δ≤|z.im| := (div_le_self (abs_nonneg _) hΔ)
  exact hle.trans_lt (hz.trans (by linarith [Real.pi_gt_three]))

lemma short_pos {Δ : ℝ} (hΔ : 1≤Δ) (T : ℝ) {z : ℂ} (hz : z∈strip) :
    0<(SpectralTest.shortTest T Δ z).re := by
  rw [SpectralTest.shortTest,Complex.add_re]
  apply add_pos (CoshSqrtRightPlane.reciprocal_pos (shifted_im hΔ T hz))
  apply CoshSqrtRightPlane.reciprocal_pos
  simpa only [Complex.ofReal_neg,sub_neg_eq_add] using shifted_im hΔ (-T) hz

lemma short_differentiable {Δ : ℝ} (hΔ : 1≤Δ) (T : ℝ) {z : ℂ} (hz : z∈strip) :
    DifferentiableAt ℂ (SpectralTest.shortTest T Δ) z := by
  unfold SpectralTest.shortTest
  apply DifferentiableAt.add
  · apply DifferentiableAt.div (differentiableAt_const (1:ℂ))
      (Complex.differentiable_cosh.differentiableAt.comp z (by fun_prop))
    exact CoshSqrtRightPlane.cosh_nonzero (shifted_im hΔ T hz)
  · apply DifferentiableAt.div (differentiableAt_const (1:ℂ))
      (Complex.differentiable_cosh.differentiableAt.comp z (by fun_prop))
    apply CoshSqrtRightPlane.cosh_nonzero
    simpa only [Complex.ofReal_neg,sub_neg_eq_add] using shifted_im hΔ (-T) hz

/-- The actual branch is the normalized Gamma root times the principal paired-sech root. -/
def root (T Δ : ℝ) (z : ℂ) : ℂ :=
  LowTestHolomorphicRoot.root z*Complex.sqrt (SpectralTest.shortTest T Δ z)/
    (Real.sqrt (T^2+1/4):ℂ)

lemma even (T Δ : ℝ) (z : ℂ) : root T Δ (-z)=root T Δ z := by
  simp only [root,LowTestHolomorphicRoot.even,SpectralTest.shortTest_even]

lemma holomorphic {Δ : ℝ} (hΔ : 1≤Δ) (T : ℝ) :
    DifferentiableOn ℂ (root T Δ) strip := by
  apply DifferentiableOn.div_const
  apply LowTestHolomorphicRoot.holomorphic.mul
  intro z hz
  exact ((Complex.differentiableAt_sqrt (Or.inl (short_pos hΔ T hz))).comp z
    (short_differentiable hΔ T hz)).differentiableWithinAt

lemma continuous_real (T Δ : ℝ) : Continuous (fun t : ℝ => root T Δ (t:ℂ)) := by
  apply Continuous.div_const
  apply LowTestHolomorphicRoot.continuous_real.mul
  exact Complex.continuousOn_sqrt.comp_continuous (SpectralTest.continuous_shortTest_real T Δ)
    (fun t => Or.inl (SpectralTest.shortTest_real_pos T Δ t))

lemma short_real_im (T Δ t : ℝ) : (SpectralTest.shortTest T Δ (t:ℂ)).im=0 := by
  rw [SpectralTest.shortTest_real];rfl

lemma real_eq (T Δ t : ℝ) : root T Δ (t:ℂ)=
    ((Real.sqrt ((t^2+1/4)/Real.cosh (Real.pi*t))*
      Real.sqrt (SpectralTest.shortTest T Δ (t:ℂ)).re/Real.sqrt (T^2+1/4):ℝ):ℂ) := by
  rw [root,LowTestHolomorphicRoot.real_eq_sqrt,CoshSqrtRightPlane.sqrt_real
    (short_real_im T Δ t) (SpectralTest.shortTest_real_pos T Δ t).le]
  push_cast
  rfl

lemma real_im (T Δ t : ℝ) : (root T Δ (t:ℂ)).im=0 := by rw [real_eq];rfl
lemma real_pos (T Δ t : ℝ) : 0<(root T Δ (t:ℂ)).re := by
  rw [real_eq,ofReal_re]
  exact div_pos (mul_pos (Real.sqrt_pos.mpr (by positivity))
    (Real.sqrt_pos.mpr (SpectralTest.shortTest_real_pos T Δ t))) (Real.sqrt_pos.mpr (by positivity))

lemma norm_real_sq (T Δ t : ℝ) : ‖root T Δ (t:ℂ)‖^2=
    ((t^2+1/4)/Real.cosh (Real.pi*t))*(SpectralTest.shortTest T Δ (t:ℂ)).re/(T^2+1/4) := by
  rw [root,norm_div,norm_mul,div_pow,mul_pow,LowTestHolomorphicRoot.norm_real_sq,
    CoshSqrtRightPlane.sqrt_norm_sq (short_real_im T Δ t) (SpectralTest.shortTest_real_pos T Δ t).le,
    Complex.norm_real,Real.norm_eq_abs,sq_abs,Real.sq_sqrt (by positivity)]

lemma normalization (T Δ t : ℝ) :
    Real.cosh (Real.pi*t)*‖root T Δ (t:ℂ)‖^2=(AdmissibleShortTest.test T Δ (t:ℂ)).re := by
  rw [norm_real_sq,AdmissibleShortTest.real_eq,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero]
  field_simp

lemma exceptional_eq {Δ ν : ℝ} (hΔ : 1≤Δ) (T : ℝ) (hν : |ν|<3/2) :
    root T Δ (I*(ν:ℂ))=((Real.sqrt (LowTestExceptionalPacket.gammaProduct ν)*
      Real.sqrt (SpectralTest.shortTest T Δ (I*(ν:ℂ))).re/Real.sqrt (T^2+1/4):ℝ):ℂ) := by
  have hp := short_pos hΔ T (z:=I*(ν:ℂ)) (by simpa [strip] using hν)
  rw [root,LowTestExceptionalPacket.root_eq_sqrt hν,CoshSqrtRightPlane.sqrt_real
    (SpectralTest.shortTest_imaginary_real T Δ ν) hp.le]
  push_cast
  rfl

lemma exceptional_im {Δ ν : ℝ} (hΔ : 1≤Δ) (T : ℝ) (hν : |ν|<3/2) :
    (root T Δ (I*(ν:ℂ))).im=0 := by rw [exceptional_eq hΔ T hν];rfl

lemma exceptional_pos {Δ ν : ℝ} (hΔ : 1≤Δ) (T : ℝ) (hν : |ν|<3/2) :
    0<(root T Δ (I*(ν:ℂ))).re := by
  rw [exceptional_eq hΔ T hν,ofReal_re]
  apply div_pos _ (Real.sqrt_pos.mpr (by positivity))
  apply mul_pos (Real.sqrt_pos.mpr (LowTestExceptionalPacket.positive hν))
  exact Real.sqrt_pos.mpr (short_pos hΔ T (by simpa [strip] using hν))

lemma norm_exceptional_sq {Δ ν : ℝ} (hΔ : 1≤Δ) (T : ℝ) (hν : |ν|<3/2) :
    ‖root T Δ (I*(ν:ℂ))‖^2=LowTestExceptionalPacket.gammaProduct ν*
      (SpectralTest.shortTest T Δ (I*(ν:ℂ))).re/(T^2+1/4) := by
  rw [exceptional_eq hΔ T hν,Complex.norm_real,Real.norm_eq_abs,sq_abs,div_pow,mul_pow,
    Real.sq_sqrt (LowTestExceptionalPacket.positive hν).le,
    Real.sq_sqrt (short_pos hΔ T (by simpa [strip] using hν)).le,Real.sq_sqrt (by positivity)]

lemma exceptional_normalization {Δ ν : ℝ} (hΔ : 1≤Δ) (T : ℝ) (hν : |ν|<1/2) :
    Real.cos (Real.pi*ν)*‖root T Δ (I*(ν:ℂ))‖^2=
      (AdmissibleShortTest.test T Δ (I*(ν:ℂ))).re := by
  rw [norm_exceptional_sq hΔ T (hν.trans (by norm_num)),LowTestExceptionalPacket.gammaProduct_eq hν,
    AdmissibleShortTest.imaginary_eq,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero]
  field_simp [(LowTestExceptionalPacket.cos_pos hν).ne']

end DirichletWeylBound.AdmissibleShortRoot
