module

public import LeanEval.DirichletWeyl.WeylBoundDraft.KLComplexForward
public import LeanEval.DirichletWeyl.WeylBoundDraft.PoincareKLSeed

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OriginalKLExceptional
open Complex Set MeasureTheory
open scoped ComplexConjugate

lemma kernel_conj (z : ℂ) (x : ℝ) :
    conj (BesselK.K (I*z) x)=BesselK.K (I*conj z) x := by
  rw [←BesselK.K_conj]
  have he : conj (I*z)=-(I*conj z) := by simp
  rw [he,BesselK.K_neg_order]

lemma transform_integrand (f : ℝ→ℂ) (z : ℂ) {y : ℝ} (hy : 0<y) :
    PoincareKLSeed.seed (2*Real.pi) f y/(y:ℂ)^2 *
        conj (OriginalPoincareBessel.profile (I*z) 1 y)=
      (2*Real.pi:ℝ)*(f ((2*Real.pi)*y)*
        BesselK.K (I*conj z) ((2*Real.pi)*y)/(((2*Real.pi)*y:ℝ):ℂ)) := by
  have hs : (Real.sqrt y:ℂ)^2=(y:ℂ) := by exact_mod_cast Real.sq_sqrt hy.le
  have hy0 := Complex.ofReal_ne_zero.mpr hy.ne'
  have hp : (2*Real.pi:ℂ)≠0 := by exact_mod_cast (mul_pos (by norm_num : (0:ℝ)<2) Real.pi_pos).ne'
  simp only [PoincareKLSeed.seed,OriginalPoincareBessel.profile,Int.cast_one,abs_one,mul_one,
    map_mul,conj_ofReal,kernel_conj,ofReal_mul,ofReal_ofNat]
  field_simp
  linear_combination f ((2*Real.pi)*y)*BesselK.K (I*conj z) ((2*Real.pi)*y)*hs

/-- The literal Hermitian original transform uses the conjugated spectral parameter. -/
theorem transform_eq (f : ℝ→ℂ) (z : ℂ) :
    OriginalPoincareBessel.transform (I*z) 1 (PoincareKLSeed.seed (2*Real.pi) f)=
      KLComplexForward.value f (conj z) := by
  have hp : (0:ℝ)<2*Real.pi := mul_pos (by norm_num) Real.pi_pos
  have hpC : (2*Real.pi:ℂ)≠0 := by exact_mod_cast hp.ne'
  unfold OriginalPoincareBessel.transform KLComplexForward.value
  calc
    _ = ∫ y in Ioi (0:ℝ),(2*Real.pi:ℝ)*(f ((2*Real.pi)*y)*
        BesselK.K (I*conj z) ((2*Real.pi)*y)/(((2*Real.pi)*y:ℝ):ℂ)) :=
      setIntegral_congr_fun measurableSet_Ioi (fun y hy => transform_integrand f z hy)
    _ = _ := by
      rw [integral_const_mul,integral_comp_mul_left_Ioi
        (fun x:ℝ => f x*BesselK.K (I*conj z) x/(x:ℂ)) 0 hp,mul_zero,Complex.real_smul]
      push_cast
      rw [←mul_assoc,mul_inv_cancel₀ hpC,one_mul]

theorem integrable_transform {f : ℝ→ℂ} (hf : ContinuousOn f (Ioi 0))
    (hi : IntegrableOn (fun x : ℝ => ‖f x‖/x^2) (Ioi 0)) {z : ℂ}
    (hz : |z.im|<1) :
    IntegrableOn (fun y : ℝ => PoincareKLSeed.seed (2*Real.pi) f y/(y:ℂ)^2 *
      conj (OriginalPoincareBessel.profile (I*z) 1 y)) (Ioi 0) := by
  have hp : (0:ℝ)<2*Real.pi := mul_pos (by norm_num) Real.pi_pos
  have hz' : conj z∈KLComplexForward.strip := by simpa [KLComplexForward.strip] using hz
  have h := (integrableOn_Ioi_comp_mul_left_iff
    (fun x:ℝ => f x*BesselK.K (I*conj z) x/(x:ℂ)) 0 hp).mpr
    (by simpa only [mul_zero] using KLComplexForward.integrable hf hi hz')
  apply (h.const_mul ((2*Real.pi:ℝ):ℂ)).congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  exact (transform_integrand f z hy).symm

lemma transform_real_order (f : ℝ→ℂ) (ν : ℝ) :
    OriginalPoincareBessel.transform (ν:ℂ) 1 (PoincareKLSeed.seed (2*Real.pi) f)=
      KLComplexForward.value f (I*(ν:ℂ)) := by
  have h := transform_eq f (-I*(ν:ℂ))
  have he : I*(-I*(ν:ℂ))=(ν:ℂ) := by simp [←mul_assoc]
  simpa only [he,map_mul,map_neg,conj_I,neg_neg,conj_ofReal] using h

end DirichletWeylBound.OriginalKLExceptional
