module

public import LeanEval.DirichletWeyl.WeylBoundDraft.BoundaryChannelDensityNormalization

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.ActualPureAxisChannelDensity
open Complex CubicAFEIndex BoundaryChannelDensityNormalization
open scoped ComplexConjugate
variable {q : ℕ} [NeZero q]

abbrev row (χ : DirichletCharacter ℂ q) : ZMod q×ZMod q→ℂ :=
  fun cd=>BoundaryPartialFourierDecomposition.axis (AxisTwistCharacters.character χ) cd.1 cd.2

def weight (χ : DirichletCharacter ℂ q) (t : ℝ) : ℝ := ‖axisScalar χ t‖^2/(2*Real.pi)

lemma weight_nonneg (χ : DirichletCharacter ℂ q) (t : ℝ) : 0≤weight χ t := by
  unfold weight;positivity

lemma counting_weight (C : ℂ) :
    ((Nat.totient q:ℂ)/((Nat.totient q:ℝ):ℂ))/(2*Real.pi:ℂ)*((‖C‖^2:ℝ):ℂ)=
      (‖C‖^2/(2*Real.pi):ℝ) := by
  have hφ : (Nat.totient q:ℂ)≠0 := by exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos q)).ne'
  push_cast
  rw [div_self hφ]
  ring

lemma low_summable (χ : DirichletCharacter ℂ q) (T t : ℝ) :
    Summable (fun p=>AllCuspAFEAtomDensity.lowTerm χ (AxisTwistCharacters.character χ)
      (row χ) (Nat.totient q) T p t) := by
  apply summable_of_factor χ _ 1 (InducingPairData.one_even q) _ _ (axisScalar χ t) _
    (AFEWeightedLowPacket.packet T χ) t
  · intro n hn
    simpa only [row,inv_one,mul_one] using axis_factor χ t n hn
  · exact fun p=>AFEWeightedLowPacket.product T χ 1 2 (secondArgument_pos p) t

lemma short_summable (χ : DirichletCharacter ℂ q) (T Δ t : ℝ) :
    Summable (fun p=>AllCuspAFEAtomDensity.shortTerm χ (AxisTwistCharacters.character χ)
      (row χ) (Nat.totient q) T Δ p t) := by
  apply summable_of_factor χ _ 1 (InducingPairData.one_even q) _ _ (axisScalar χ t) _
    (AFEWeightedShortPacket.packet T Δ χ) t
  · intro n hn
    simpa only [row,inv_one,mul_one] using axis_factor χ t n hn
  · exact fun p=>AFEWeightedShortPacket.product T Δ χ 1 2 (secondArgument_pos p) t

lemma low_sum (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (hq : q≠1) (T t : ℝ) :
    (∑' p,AllCuspAFEAtomDensity.lowTerm χ (AxisTwistCharacters.character χ)
      (row χ) (Nat.totient q) T p t)=if 0<t then
        (weight χ t:ℂ)*SpectralTest.lowTest T (t:ℂ)*
          ((‖χ.LFunction (CompletedKernel.centralPoint t)‖^6:ℝ):ℂ) else 0 := by
  have H := sum_of_factor χ (AxisTwistCharacters.character χ) 1 (χ^2) hχ
    (PureAxisInducing.data χ).1 (PureAxisInducing.data χ).2.2.1 hq (InducingPairData.one_even q)
    (row χ) (Nat.totient q) (axisScalar χ t) _ (AFEWeightedLowPacket.packet T χ) t
    (fun n hn=>by simpa only [row,inv_one,mul_one] using axis_factor χ t n hn)
    (fun p=>AFEWeightedLowPacket.product T χ 1 2 (secondArgument_pos p) t)
  simpa only [counting_weight,weight,AllCuspAFEAtomDensity.lowTerm,inv_one,mul_one] using H

lemma short_sum (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (hq : q≠1) (T Δ t : ℝ) :
    (∑' p,AllCuspAFEAtomDensity.shortTerm χ (AxisTwistCharacters.character χ)
      (row χ) (Nat.totient q) T Δ p t)=if 0<t then
        (weight χ t:ℂ)*AdmissibleShortTest.test T Δ (t:ℂ)*
          ((‖χ.LFunction (CompletedKernel.centralPoint t)‖^6:ℝ):ℂ) else 0 := by
  have H := sum_of_factor χ (AxisTwistCharacters.character χ) 1 (χ^2) hχ
    (PureAxisInducing.data χ).1 (PureAxisInducing.data χ).2.2.1 hq (InducingPairData.one_even q)
    (row χ) (Nat.totient q) (axisScalar χ t) _ (AFEWeightedShortPacket.packet T Δ χ) t
    (fun n hn=>by simpa only [row,inv_one,mul_one] using axis_factor χ t n hn)
    (fun p=>AFEWeightedShortPacket.product T Δ χ 1 2 (secondArgument_pos p) t)
  simpa only [counting_weight,weight,AllCuspAFEAtomDensity.shortTerm,inv_one,mul_one] using H

lemma low_nonneg (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (hq : q≠1) (T t : ℝ) :
    0≤(∑' p,AllCuspAFEAtomDensity.lowTerm χ (AxisTwistCharacters.character χ)
      (row χ) (Nat.totient q) T p t).re := by
  rw [low_sum χ hχ hq]
  split_ifs
  · simp only [mul_re,mul_im,ofReal_re,ofReal_im,zero_mul,mul_zero,sub_zero,add_zero]
    exact mul_nonneg (mul_nonneg (weight_nonneg χ t)
      (SpectralTest.lowTest_real_nonneg T t)) (by positivity)
  · simp

lemma short_nonneg (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (hq : q≠1) (T Δ t : ℝ) :
    0≤(∑' p,AllCuspAFEAtomDensity.shortTerm χ (AxisTwistCharacters.character χ)
      (row χ) (Nat.totient q) T Δ p t).re := by
  rw [short_sum χ hχ hq]
  split_ifs
  · simp only [mul_re,mul_im,ofReal_re,ofReal_im,zero_mul,mul_zero,sub_zero,add_zero]
    exact mul_nonneg (mul_nonneg (weight_nonneg χ t)
      (AdmissibleShortTest.real_pos T Δ t).le) (by positivity)
  · simp

end DirichletWeylBound.ActualPureAxisChannelDensity
