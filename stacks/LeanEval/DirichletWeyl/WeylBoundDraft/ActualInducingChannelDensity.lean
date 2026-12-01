module

public import LeanEval.DirichletWeyl.WeylBoundDraft.BoundaryChannelDensityNormalization

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.ActualInducingChannelDensity
open Complex CubicAFEIndex MixedInducingPair BoundaryChannelDensityNormalization
open scoped ComplexConjugate
variable {a b : ℕ} [NeZero a] [NeZero b]

/-- The exact frame-normalized mixed weight after cancelling only the original cosh and mass. -/
def mixedWeight (h : a.Coprime b) (χ : DirichletCharacter ℂ (a*b)) (t : ℝ) : ℝ :=
  ‖mixedScalar h χ t‖^2/(2*Real.pi*b)

lemma mixedWeight_nonneg (h : a.Coprime b) (χ : DirichletCharacter ℂ (a*b)) (t : ℝ) :
    0≤mixedWeight h χ t := by unfold mixedWeight;positivity

lemma counting_weight (C : ℂ) :
    ((Nat.totient (a*b):ℂ)/(((b:ℝ)*Nat.totient (a*b):ℝ):ℂ))/(2*Real.pi:ℂ)*((‖C‖^2:ℝ):ℂ)=
      (‖C‖^2/(2*Real.pi*b):ℝ) := by
  have hφ : (Nat.totient (a*b):ℂ)≠0 := by
    exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos (a*b))).ne'
  push_cast
  field_simp

lemma mixed_low_summable (h : a.Coprime b) (hb : 1<b) (χ : DirichletCharacter ℂ (a*b))
    (T t : ℝ) : Summable (fun p=>AllCuspAFEAtomDensity.lowTerm χ (psi h χ)
      (fun cd=>MixedDivisorHecke.row h χ cd.1 cd.2) ((b:ℝ)*Nat.totient (a*b)) T p t) :=
  summable_of_factor χ (psi h χ) (mu h χ) (even h χ).1 _ _ (mixedScalar h χ t) _
    (AFEWeightedLowPacket.packet T χ) t (mixed_factor h hb χ t)
    (fun p=>AFEWeightedLowPacket.product T χ 1 2 (secondArgument_pos p) t)

lemma mixed_short_summable (h : a.Coprime b) (hb : 1<b) (χ : DirichletCharacter ℂ (a*b))
    (T Δ t : ℝ) : Summable (fun p=>AllCuspAFEAtomDensity.shortTerm χ (psi h χ)
      (fun cd=>MixedDivisorHecke.row h χ cd.1 cd.2) ((b:ℝ)*Nat.totient (a*b)) T Δ p t) :=
  summable_of_factor χ (psi h χ) (mu h χ) (even h χ).1 _ _ (mixedScalar h χ t) _
    (AFEWeightedShortPacket.packet T Δ χ) t (mixed_factor h hb χ t)
    (fun p=>AFEWeightedShortPacket.product T Δ χ 1 2 (secondArgument_pos p) t)

lemma mixed_low_sum (h : a.Coprime b) (hb : 1<b) (χ : DirichletCharacter ℂ (a*b))
    (hχ : χ.IsPrimitive) (hq : a*b≠1) (T t : ℝ) :
    (∑' p,AllCuspAFEAtomDensity.lowTerm χ (psi h χ)
      (fun cd=>MixedDivisorHecke.row h χ cd.1 cd.2) ((b:ℝ)*Nat.totient (a*b)) T p t)=
        if 0<t then (mixedWeight h χ t:ℂ)*SpectralTest.lowTest T (t:ℂ)*
          ((‖(χ*(mu h χ)⁻¹).LFunction (CompletedKernel.centralPoint t)‖^6:ℝ):ℂ) else 0 := by
  have H := sum_of_factor χ (psi h χ) (mu h χ) (nu h χ) hχ (pair h χ) (level h χ) hq
    (even h χ).1 (fun cd=>MixedDivisorHecke.row h χ cd.1 cd.2) ((b:ℝ)*Nat.totient (a*b))
    (mixedScalar h χ t) _ (AFEWeightedLowPacket.packet T χ) t (mixed_factor h hb χ t)
    (fun p=>AFEWeightedLowPacket.product T χ 1 2 (secondArgument_pos p) t)
  simpa only [counting_weight,mixedWeight,AllCuspAFEAtomDensity.lowTerm] using H

lemma mixed_short_sum (h : a.Coprime b) (hb : 1<b) (χ : DirichletCharacter ℂ (a*b))
    (hχ : χ.IsPrimitive) (hq : a*b≠1) (T Δ t : ℝ) :
    (∑' p,AllCuspAFEAtomDensity.shortTerm χ (psi h χ)
      (fun cd=>MixedDivisorHecke.row h χ cd.1 cd.2) ((b:ℝ)*Nat.totient (a*b)) T Δ p t)=
        if 0<t then (mixedWeight h χ t:ℂ)*AdmissibleShortTest.test T Δ (t:ℂ)*
          ((‖(χ*(mu h χ)⁻¹).LFunction (CompletedKernel.centralPoint t)‖^6:ℝ):ℂ) else 0 := by
  have H := sum_of_factor χ (psi h χ) (mu h χ) (nu h χ) hχ (pair h χ) (level h χ) hq
    (even h χ).1 (fun cd=>MixedDivisorHecke.row h χ cd.1 cd.2) ((b:ℝ)*Nat.totient (a*b))
    (mixedScalar h χ t) _ (AFEWeightedShortPacket.packet T Δ χ) t (mixed_factor h hb χ t)
    (fun p=>AFEWeightedShortPacket.product T Δ χ 1 2 (secondArgument_pos p) t)
  simpa only [counting_weight,mixedWeight,AllCuspAFEAtomDensity.shortTerm] using H

lemma mixed_low_nonneg (h : a.Coprime b) (hb : 1<b) (χ : DirichletCharacter ℂ (a*b))
    (hχ : χ.IsPrimitive) (hq : a*b≠1) (T t : ℝ) :
    0≤(∑' p,AllCuspAFEAtomDensity.lowTerm χ (psi h χ)
      (fun cd=>MixedDivisorHecke.row h χ cd.1 cd.2) ((b:ℝ)*Nat.totient (a*b)) T p t).re := by
  rw [mixed_low_sum h hb χ hχ hq]
  split_ifs
  · simp only [mul_re,mul_im,ofReal_re,ofReal_im,zero_mul,mul_zero,sub_zero,add_zero]
    exact mul_nonneg (mul_nonneg (mixedWeight_nonneg h χ t)
      (SpectralTest.lowTest_real_nonneg T t)) (by positivity)
  · simp

lemma mixed_short_nonneg (h : a.Coprime b) (hb : 1<b) (χ : DirichletCharacter ℂ (a*b))
    (hχ : χ.IsPrimitive) (hq : a*b≠1) (T Δ t : ℝ) :
    0≤(∑' p,AllCuspAFEAtomDensity.shortTerm χ (psi h χ)
      (fun cd=>MixedDivisorHecke.row h χ cd.1 cd.2) ((b:ℝ)*Nat.totient (a*b)) T Δ p t).re := by
  rw [mixed_short_sum h hb χ hχ hq]
  split_ifs
  · simp only [mul_re,mul_im,ofReal_re,ofReal_im,zero_mul,mul_zero,sub_zero,add_zero]
    exact mul_nonneg (mul_nonneg (mixedWeight_nonneg h χ t)
      (AdmissibleShortTest.real_pos T Δ t).le) (by positivity)
  · simp

end DirichletWeylBound.ActualInducingChannelDensity
