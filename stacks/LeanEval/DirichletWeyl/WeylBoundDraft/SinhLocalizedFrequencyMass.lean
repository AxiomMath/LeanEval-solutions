module

import LeanEval.DirichletWeyl.WeylBoundDraft.ScaledVariationTransfer
import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter
namespace DirichletWeylBound.SinhLocalizedFrequencyMass

/-- Curvature on the middle band and actual quadratic decay off it give square-root total mass.
This statement requires H>=1 and does not discard a small-radius contribution. -/
theorem exists_bound {K : ℝ}(hK : 1≤K) : ∃C : ℝ,0<C ∧
    ∀{E : Type*}[NormedAddCommGroup E]{f : ℝ→E}{H A : ℝ},
      1≤H → 0≤A → AEStronglyMeasurable f →
      (∀y : ℝ,(K*|y|≤H ∨ 4*K*H≤|y|) → ‖f y‖≤A/(H+|y|)^2) →
      (∀y : ℝ,y≠0 → ‖f y‖≤A/Real.sqrt |y|) →
      Integrable f ∧ (∫y : ℝ,‖f y‖)≤C*A*Real.sqrt H := by
  have hK0 : 0<K := by linarith only [hK]
  let C := 8*K*Real.sqrt K+ScaledVariationTransfer.kernelMass+1
  have hm0 := ScaledVariationTransfer.kernelMass_nonneg
  refine ⟨C,by dsimp [C];positivity,?_⟩
  intro E _ f H A hH hA hf hoff hcurv
  have hH0 : 0<H := by linarith only [hH]
  let R := 4*K*H
  have hR : 0<R := by dsimp [R];positivity
  let B := A*Real.sqrt K/Real.sqrt H
  have hB : 0≤B := by dsimp [B];positivity
  let mid : ℝ→ℝ := (Icc (-R) R).indicator (fun _=>B)
  let tail : ℝ→ℝ := fun y=>A/H^2*(1/(1+H⁻¹*|y|)^2)
  have ht (y : ℝ) : tail y=A/(H+|y|)^2 := by
    dsimp [tail]
    field_simp
  have hmid : Integrable mid :=
    (integrableOn_const (isCompact_Icc.measure_lt_top.ne)).integrable_indicator measurableSet_Icc
  have htail : Integrable tail := (ShortSmallTail.integrable_scaled_kernel (inv_pos.mpr hH0)).const_mul (A/H^2)
  have hmajor (y : ℝ) : ‖f y‖≤mid y+tail y := by
    have hmid0 : 0≤mid y := indicator_nonneg (fun _ _=>hB) y
    have ht0 : 0≤tail y := by rw [ht];positivity
    by_cases hout : K*|y|≤H ∨ 4*K*H≤|y|
    · exact (hoff y hout).trans (by rw [ht];linarith only [hmid0])
    · have hlo : H<K*|y| := lt_of_not_ge (fun h=>hout (.inl h))
      have hhi : |y|<R := lt_of_not_ge (fun h=>hout (.inr h))
      have hy : y≠0 := by
        intro hy
        subst y
        simp only [abs_zero,mul_zero] at hlo
        exact (not_lt_of_ge hH0.le) hlo
      have hy0 : 0<Real.sqrt |y| := Real.sqrt_pos.mpr (abs_pos.mpr hy)
      have hs : Real.sqrt H≤Real.sqrt K*Real.sqrt |y| := by
        rw [←Real.sqrt_mul hK0.le]
        exact Real.sqrt_le_sqrt hlo.le
      have hb : A/Real.sqrt |y|≤B := by
        dsimp [B]
        apply (div_le_div_iff₀ hy0 (Real.sqrt_pos.mpr hH0)).mpr
        nlinarith only [mul_le_mul_of_nonneg_left hs hA]
      have hmem : y∈Icc (-R) R := abs_le.mp hhi.le
      change ‖f y‖≤(Icc (-R) R).indicator (fun _=>B) y+tail y
      rw [indicator_of_mem hmem]
      exact (hcurv y hy).trans (hb.trans (le_add_of_nonneg_right ht0))
  have hi : Integrable f := (hmid.add htail).mono' hf (Eventually.of_forall hmajor)
  refine ⟨hi,?_⟩
  have hmi : (∫y : ℝ,mid y)=8*K*A*Real.sqrt K*Real.sqrt H := by
    dsimp [mid]
    rw [integral_indicator measurableSet_Icc,setIntegral_const,Measure.real,Real.volume_Icc,
      ENNReal.toReal_ofReal (by linarith only [hR] : 0≤R-(-R)),smul_eq_mul]
    dsimp [R,B]
    have hs := Real.sq_sqrt hH0.le
    field_simp
    rw [hs]
    ring
  have hti : (∫y : ℝ,tail y)=A*ScaledVariationTransfer.kernelMass/H := by
    dsimp [tail]
    rw [integral_const_mul,ShortSmallTail.integral_scaled_kernel (inv_pos.mpr hH0)]
    change A/H^2*(ScaledVariationTransfer.kernelMass/H⁻¹)=_
    field_simp
  have hHsqrt : 1≤Real.sqrt H := by simpa using Real.sqrt_le_sqrt hH
  have hinv : 1/H≤Real.sqrt H := (div_le_one hH0).mpr hH |>.trans hHsqrt
  calc
    _ ≤ ∫y : ℝ,mid y+tail y := integral_mono hi.norm (hmid.add htail) hmajor
    _ = 8*K*A*Real.sqrt K*Real.sqrt H+A*ScaledVariationTransfer.kernelMass/H := by
      rw [integral_add hmid htail,hmi,hti]
    _ ≤ 8*K*A*Real.sqrt K*Real.sqrt H+A*ScaledVariationTransfer.kernelMass*Real.sqrt H := by
      apply add_le_add le_rfl
      simpa only [div_eq_mul_inv,one_div,mul_assoc,one_mul] using
        mul_le_mul_of_nonneg_left hinv (mul_nonneg hA hm0)
    _ ≤ C*A*Real.sqrt H := by
      dsimp [C]
      nlinarith only [mul_nonneg hA (Real.sqrt_nonneg H)]

end DirichletWeylBound.SinhLocalizedFrequencyMass
