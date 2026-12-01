module

public import LeanEval.DirichletWeyl.WeylBoundDraft.KLLowTestExceptional
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalKLExceptional
public import LeanEval.DirichletWeyl.WeylBoundDraft.LowTestExceptionalPacket
public import LeanEval.DirichletWeyl.WeylBoundDraft.LowTestSeedExponential

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OriginalKLLowTestExceptional
open Complex Set MeasureTheory
open scoped ComplexConjugate

/-- Exceptional inversion for the literal original low-test seed; the spatial moment is explicit. -/
theorem transform_of_moment (T : ℝ) (hT : 0<T)
    (hi : IntegrableOn (fun x : ℝ => ‖KLLowTestExceptional.synthesis T x‖/x^2) (Ioi 0))
    {ν : ℝ} (hν : |ν|<1) :
    OriginalPoincareBessel.transform (ν:ℂ) 1 (OriginalKLLowTest.seed T)=
      LowTestSquareRootPacket.packet T (I*(ν:ℂ)) := by
  rw [show OriginalKLLowTest.seed T=PoincareKLSeed.seed (2*Real.pi) (KLLowTestExceptional.synthesis T) from rfl,
    OriginalKLExceptional.transform_real_order]
  exact KLLowTestExceptional.inversion T hT hi (by simpa using hν)

theorem integrable_transform_of_moment (T : ℝ) (hT : 0<T)
    (hi : IntegrableOn (fun x : ℝ => ‖KLLowTestExceptional.synthesis T x‖/x^2) (Ioi 0))
    {ν : ℝ} (hν : |ν|<1) :
    IntegrableOn (fun y : ℝ => OriginalKLLowTest.seed T y/(y:ℂ)^2 *
      conj (OriginalPoincareBessel.profile (ν:ℂ) 1 y)) (Ioi 0) := by
  have h := OriginalKLExceptional.integrable_transform (KLLowTestExceptional.continuous T hT) hi
    (z:=-I*(ν:ℂ)) (by simpa using hν)
  have he : I*(-I*(ν:ℂ))=(ν:ℂ) := by simp [←mul_assoc]
  simpa only [he,OriginalKLLowTest.seed,OriginalKLSynthesisSeed.seed,KLLowTestExceptional.synthesis] using h

lemma packet_normalization (T : ℝ) {ν : ℝ} (hν : |ν|<1/2) :
    Real.cos (Real.pi*ν)*‖LowTestSquareRootPacket.packet T (I*(ν:ℂ))‖^2=
      (SpectralTest.lowTest T (I*(ν:ℂ))).re := by
  rw [LowTestExceptionalPacket.norm_packet_sq T (hν.trans (by norm_num)),
    LowTestExceptionalPacket.gammaProduct_eq hν,SpectralTest.lowTest_imaginary,ofReal_re]
  field_simp [(LowTestExceptionalPacket.cos_pos hν).ne']

theorem normalization_of_moment (T : ℝ) (hT : 0<T)
    (hi : IntegrableOn (fun x : ℝ => ‖KLLowTestExceptional.synthesis T x‖/x^2) (Ioi 0))
    {ν : ℝ} (hν : |ν|<1/2) :
    Real.cos (Real.pi*ν)*‖OriginalPoincareBessel.transform (ν:ℂ) 1 (OriginalKLLowTest.seed T)‖^2=
      (SpectralTest.lowTest T (I*(ν:ℂ))).re := by
  rw [transform_of_moment T hT hi (hν.trans (by norm_num))]
  exact packet_normalization T hν

theorem spatial_moment (T : ℝ) (hT : 0<T) :
    IntegrableOn (fun x : ℝ => ‖KLLowTestExceptional.synthesis T x‖/x^2) (Ioi 0) :=
  KLLowTestExceptional.moment_of_profile T hT (LowTestSeedExponential.integrable_moment T hT)

/-- The genuine lowTest producer discharges the analytic continuation moment premise. -/
theorem inversion (T : ℝ) (hT : 0<T) {z : ℂ} (hz : |z.im|<1) :
    KLComplexForward.value (KLLowTestExceptional.synthesis T) z=LowTestSquareRootPacket.packet T z :=
  KLLowTestExceptional.inversion T hT (spatial_moment T hT) hz

theorem transform (T : ℝ) (hT : 0<T) {ν : ℝ} (hν : |ν|<1) :
    OriginalPoincareBessel.transform (ν:ℂ) 1 (OriginalKLLowTest.seed T)=
      LowTestSquareRootPacket.packet T (I*(ν:ℂ)) :=
  transform_of_moment T hT (spatial_moment T hT) hν

theorem integrable_transform (T : ℝ) (hT : 0<T) {ν : ℝ} (hν : |ν|<1) :
    IntegrableOn (fun y : ℝ => OriginalKLLowTest.seed T y/(y:ℂ)^2 *
      conj (OriginalPoincareBessel.profile (ν:ℂ) 1 y)) (Ioi 0) :=
  integrable_transform_of_moment T hT (spatial_moment T hT) hν

theorem transform_positive (T : ℝ) (hT : 0<T) {ν : ℝ} (hν : |ν|<1/2) :
    (OriginalPoincareBessel.transform (ν:ℂ) 1 (OriginalKLLowTest.seed T)).im=0 ∧
      0<(OriginalPoincareBessel.transform (ν:ℂ) 1 (OriginalKLLowTest.seed T)).re := by
  rw [transform T hT (hν.trans (by norm_num))]
  exact ⟨LowTestExceptionalPacket.packet_im T (hν.trans (by norm_num)),
    LowTestExceptionalPacket.packet_re_pos hT (hν.trans (by norm_num))⟩

/-- Exact exceptional spectral multiplier, including order zero and true original conjugation. -/
theorem normalization (T : ℝ) (hT : 0<T) {ν : ℝ} (hν : |ν|<1/2) :
    Real.cos (Real.pi*ν)*‖OriginalPoincareBessel.transform (ν:ℂ) 1 (OriginalKLLowTest.seed T)‖^2=
      (SpectralTest.lowTest T (I*(ν:ℂ))).re :=
  normalization_of_moment T hT (spatial_moment T hT) hν

end DirichletWeylBound.OriginalKLLowTestExceptional
