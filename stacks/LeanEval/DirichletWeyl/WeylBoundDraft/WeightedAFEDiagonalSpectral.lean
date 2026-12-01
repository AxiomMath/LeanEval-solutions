module

public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalKLMixedDiagonal
public import LeanEval.DirichletWeyl.WeylBoundDraft.WeightedAFEGeometry

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.WeightedAFEDiagonalSpectral
open Complex MeasureTheory Set CubicAFEIndex
open scoped ComplexConjugate
variable (T:ℝ) (hT:0<T) {q:ℕ} [NeZero q] (χ:DirichletCharacter ℂ q)

/-- The actual two-AFE spectral diagonal density, before the 2/pi² measure constant. -/
def kernel (p:EisensteinAFE.CubicIndex q) (t:ℝ) : ℂ :=
  WeightedAFEGeometry.test T χ p t*(t:ℂ)*(Real.tanh (Real.pi*t):ℂ)

lemma packet_density (p:EisensteinAFE.CubicIndex q) (t:ℝ) :
    AFEWeightedLowPacket.packet T χ 1 (firstArgument p) t*
      conj (AFEWeightedLowPacket.packet T χ 2 (secondArgument p) t)*(t:ℂ)*(Real.sinh (Real.pi*t):ℂ)=kernel T χ p t := by
  rw [AFEWeightedLowPacket.product T χ 1 2 (secondArgument_pos p),kernel,WeightedAFEGeometry.test,
    Real.tanh_eq_sinh_div_cosh,ofReal_div]
  ring

include hT in
/-- The actual mixed spatial diagonal equals the exact noncompact KL spectral pairing. -/
lemma mixed_identity (p:EisensteinAFE.CubicIndex q) :
    (∫y:ℝ in Ioi 0,MixedSeedDiagonal.kernel
      (OriginalKLAFEWeightedLow.seed T χ 1 (firstArgument p))
      (OriginalKLAFEWeightedLow.seed T χ 2 (secondArgument p)) y)=
      (2/Real.pi^2:ℂ)*(∫t:ℝ in Ioi 0,kernel T χ p t) := by
  have H := OriginalKLMixedDiagonal.identity
    (AFEWeightedLowPacket.packet T χ 1 (firstArgument p)) (AFEWeightedLowPacket.packet T χ 2 (secondArgument p))
    (AFEWeightedLowPacket.continuous T χ 1 (by norm_num) (firstArgument_pos p))
    (AFEWeightedLowPacket.continuous T χ 2 (by norm_num) (secondArgument_pos p))
    (AFEWeightedLowSchwartz.profile T hT χ 1 (by norm_num) (firstArgument p) (firstArgument_pos p))
    (AFEWeightedLowSchwartz.profile T hT χ 2 (by norm_num) (secondArgument p) (secondArgument_pos p))
    (OriginalKLAFEWeightedLow.weighted_eq T hT χ 1 (by norm_num) (firstArgument p) (firstArgument_pos p))
    (OriginalKLAFEWeightedLow.weighted_eq T hT χ 2 (by norm_num) (secondArgument p) (secondArgument_pos p))
  simpa only [OriginalKLAFEWeightedLow.seed,packet_density] using H

include hT in
lemma integrable_kernel (p:EisensteinAFE.CubicIndex q) : IntegrableOn (kernel T χ p) (Ioi 0) := by
  have hi := KLWholelineBilinear.integrable_spectral
    (AFEWeightedLowPacket.packet T χ 1 (firstArgument p)) (AFEWeightedLowPacket.packet T χ 2 (secondArgument p))
    (AFEWeightedLowPacket.continuous T χ 1 (by norm_num) (firstArgument_pos p))
    (AFEWeightedLowPacket.continuous T χ 2 (by norm_num) (secondArgument_pos p))
    (AFEWeightedLowSchwartz.profile T hT χ 1 (by norm_num) (firstArgument p) (firstArgument_pos p))
    (AFEWeightedLowSchwartz.profile T hT χ 2 (by norm_num) (secondArgument p) (secondArgument_pos p))
    (OriginalKLAFEWeightedLow.weighted_eq T hT χ 1 (by norm_num) (firstArgument p) (firstArgument_pos p))
    (OriginalKLAFEWeightedLow.weighted_eq T hT χ 2 (by norm_num) (secondArgument p) (secondArgument_pos p))
  have hh := (KLHilbertMeasures.integrable_weighted KLHilbertMeasures.continuous_spectralWeight
    (fun t => (KLHilbertMeasures.spectralWeight_pos t).le)
      (fun t:ℝ => AFEWeightedLowPacket.packet T χ 1 (firstArgument p) t*
        conj (AFEWeightedLowPacket.packet T χ 2 (secondArgument p) t))).mp hi
  have heq (t:ℝ) : KLHilbertMeasures.spectralWeight t •
      (AFEWeightedLowPacket.packet T χ 1 (firstArgument p) t*
        conj (AFEWeightedLowPacket.packet T χ 2 (secondArgument p) t))=(2/Real.pi^2:ℂ)*kernel T χ p t := by
    rw [←packet_density T χ p t]
    simp only [KLHilbertMeasures.spectralWeight,Complex.real_smul,ofReal_mul,ofReal_div,ofReal_pow,ofReal_ofNat]
    ring
  simp_rw [heq] at hh
  exact (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr (div_ne_zero (by norm_num : (2:ℂ)≠0) (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)))) _).mp hh

omit [NeZero q] in
/-- Taking the absolute diagonal loses only tanh≤1, preserving both true AFE factors. -/
lemma norm_kernel_le (p:EisensteinAFE.CubicIndex q) (t:ℝ) :
    ‖kernel T χ p t‖≤‖SpectralTest.lowTest T (t:ℂ)‖*|t| *
      ‖GL2AFEWeight.weight χ 1 t (firstArgument p)‖*‖GL2AFEWeight.weight χ 2 t (secondArgument p)‖ := by
  simp only [kernel,WeightedAFEGeometry.test,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact (mul_le_of_le_one_right (by positivity) (Real.abs_tanh_lt_one _).le).trans_eq (by ring)

include hT in
lemma diagonal_eq (p:EisensteinAFE.CubicIndex q) : WeightedAFEGeometry.diagonal T χ p=
    if right p=left p then (2/Real.pi^2:ℂ)*(∫t:ℝ in Ioi 0,kernel T χ p t) else 0 := by
  unfold WeightedAFEGeometry.diagonal
  rw [mixed_identity T hT χ p]

end DirichletWeylBound.WeightedAFEDiagonalSpectral
