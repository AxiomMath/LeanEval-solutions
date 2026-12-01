module

public import LeanEval.DirichletWeyl.WeylBoundDraft.BesselIOrder
public import LeanEval.DirichletWeyl.WeylBoundDraft.CoupledPlusInterior

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound.ModifiedIContour

open Complex MeasureTheory Set Filter LowPlusBessel CoupledPlusInterior BesselIOrder
open scoped Topology

noncomputable def kernel (h : ℝ → ℂ) (x t : ℝ) : ℂ :=
  dampedI (I*(2*t : ℝ)) x/(Real.cosh (Real.pi*t) : ℂ)*(t : ℂ)*h t

noncomputable def rotatedKernel (T x : ℝ) (w : ℂ) : ℂ :=
  dampedI (2 * w) x * (-I * w) * Complex.exp ((w / (T : ℂ)) ^ 2) * canceledRatio w / (T : ℂ) ^ 2

lemma differentiableOn_rotatedKernel {T x : ℝ} (hx : 0 < x) :
    DifferentiableOn ℂ (rotatedKernel T x) {w : ℂ | w.re ∈ Icc 0 (1 / 2)} := by
  intro w hw
  have hj := (differentiableAt_dampedI_order (ν := 2 * w) (by norm_num; linarith [hw.1]) hx).comp w
    (show DifferentiableAt ℂ (fun z : ℂ => 2 * z) w by fun_prop)
  have hq := differentiableAt_canceledRatio (w := w) (by rw [abs_of_nonneg hw.1]; linarith [hw.2])
  exact ((((hj.mul (by fun_prop)).mul (by fun_prop)).mul hq).div_const _).differentiableWithinAt

lemma rotatedKernel_eq (T x : ℝ) {w : ℂ} (hw1 : 1 / 2 + w ≠ 0) (hw2 : 1 / 2 - w ≠ 0) :
    rotatedKernel T x w = dampedI (I * (2 * (-I * w))) x /
      Complex.cosh ((Real.pi : ℂ) * (-I * w)) * (-I * w) * SpectralTest.lowTest T (-I * w) := by
  have hi : I * (2 * (-I * w)) = 2 * w := by ring_nf; simp
  have hc : Complex.cosh ((Real.pi : ℂ) * (-I * w)) = Complex.cos ((Real.pi : ℂ) * w) := by
    rw [show (Real.pi : ℂ) * (-I * w) = -((Real.pi : ℂ) * w) * I by ring,
      Complex.cosh_mul_I, Complex.cos_neg]
  rw [hi, hc, rotatedKernel, canceledRatio_eq hw1 hw2, SpectralTest.lowTest]
  have he : -((-I * w) / (T : ℂ)) ^ 2 = (w / (T : ℂ)) ^ 2 := by ring_nf; simp
  rw [he]
  have hp : (-I * w) ^ 2 + 1 / 4 = 1 / 4 - w ^ 2 := by ring_nf; simp [sub_eq_add_neg]
  rw [hp]
  ring

lemma norm_dampedI_strip_le {M : ℝ} (hM : 1 ≤ M)
    (hΓ : ∀ a u : ℝ, a ∈ Icc (1 / 2 : ℝ) 2 →
      ‖Complex.Gamma ((a : ℂ) + I * (u : ℂ))‖⁻¹ ≤ M * Real.exp (12 * |u|))
    {x c : ℝ} (hx : 0 < x) (hc : c ∈ Icc 0 (1 / 2 : ℝ)) (u : ℝ) :
    ‖dampedI (2 * ((c : ℂ) + (u : ℂ) * I)) x‖ ≤
      ((1 + x) * M * Real.pi / Real.sqrt Real.pi) * Real.exp (24 * |u|) := by
  have hΓ' := hΓ (2 * c + 1 / 2) (2 * u) (by constructor <;> linarith [hc.1, hc.2])
  have he : 2 * ((c : ℂ) + (u : ℂ) * I) + 1 / 2 =
      ((2 * c + 1 / 2 : ℝ) : ℂ) + I * ((2 * u : ℝ) : ℂ) := by push_cast; ring
  have hi := norm_dampedAngular_le (ν := 2 * ((c : ℂ) + (u : ℂ) * I)) (by simp; linarith [hc.1]) x
  rw [dampedI_eq,BesselJ.normalization, norm_mul, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), Complex.norm_cpow_eq_rpow_re_of_pos (by positivity), he]
  have hre : (2 * ((c : ℂ) + (u : ℂ) * I)).re = 2 * c := by simp
  rw [hre]
  simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hΓ'
  rw [show 12 * (2 * |u|) = 24 * |u| by ring] at hΓ'
  calc
    _ = ((x / 2) ^ (2 * c) * ‖Complex.Gamma (((2 * c + 1 / 2 : ℝ) : ℂ) + I * ((2 * u : ℝ) : ℂ))‖⁻¹ /
        Real.sqrt Real.pi) * ‖dampedAngular (2 * ((c : ℂ) + (u : ℂ) * I)) x‖ := by ring
    _ ≤ ((1 + x) * (M * Real.exp (24 * |u|)) / Real.sqrt Real.pi) * Real.pi := by
      gcongr
      exact half_power_le hx hc
    _ = _ := by ring

lemma exists_strip_exponential_bound {T x : ℝ} (hT : 1 ≤ T) (hx : 0 < x) :
    ∃ A : ℝ, 0 < A ∧ ∀ c ∈ Icc (0 : ℝ) (1 / 2), ∀ u : ℝ,
      ‖rotatedKernel T x ((c : ℂ) + (u : ℂ) * I)‖ ≤
        A * (1 + |u|) * Real.exp (48 * |u| - (u / T) ^ 2) := by
  obtain ⟨M, hM, hΓ⟩ := exists_gamma_strip_bound
  let A : ℝ := ((1 + x) * M * Real.pi / Real.sqrt Real.pi) * (M ^ 2 / Real.pi) * Real.exp (1 / 4) / T ^ 2
  have hT0 : 0 < T := by linarith
  refine ⟨A, by dsimp [A]; positivity, ?_⟩
  intro c hc u
  have hj := norm_dampedI_strip_le hM (fun a u ha => (hΓ a u ha).2) hx hc u
  have hq := norm_canceledRatio_strip_le hM (fun a u ha => (hΓ a u ha).1) hc u
  have he := norm_rotated_gaussian_le hT hc u
  have hw : ‖(c : ℂ) + (u : ℂ) * I‖ ≤ 1 + |u| := by
    have hh := norm_add_le (c : ℂ) ((u : ℂ) * I)
    simp only [norm_mul, norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc.1] at hh
    linarith [hc.2]
  rw [rotatedKernel, norm_div, norm_mul, norm_mul, norm_mul, norm_mul,
    norm_neg, norm_I, one_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  calc
    _ ≤ ((((1 + x) * M * Real.pi / Real.sqrt Real.pi) * Real.exp (24 * |u|)) *
        (1 + |u|) * (Real.exp (1 / 4) * Real.exp (-(u / T) ^ 2)) *
        (M ^ 2 / Real.pi * Real.exp (24 * |u|))) / T ^ 2 := by gcongr
    _ = _ := by
      dsimp [A]
      rw [show 48 * |u| - (u / T) ^ 2 = 24 * |u| + (24 * |u| + (-(u / T) ^ 2)) by ring,
        Real.exp_add, Real.exp_add]
      ring

theorem exists_strip_gaussian_majorant {T x : ℝ} (hT : 1 ≤ T) (hx : 0 < x) :
    ∃ g : ℝ → ℝ, Integrable g ∧
      (∀ c ∈ Icc (0 : ℝ) (1 / 2), ∀ u : ℝ,
        ‖rotatedKernel T x ((c : ℂ) + (u : ℂ) * I)‖ ≤ g u) ∧
      Tendsto g atTop (𝓝 0) ∧ Tendsto g atBot (𝓝 0) := by
  obtain ⟨A, hA, hbound⟩ := exists_strip_exponential_bound hT hx
  have hT0 : 0 < T := by linarith
  let g : ℝ → ℝ := fun u => (A * Real.exp ((49 * T) ^ 2)) * Real.exp (-(1 / (2 * T ^ 2)) * u ^ 2)
  have hg : Integrable g := (integrable_exp_neg_mul_sq (by positivity : 0 < 1 / (2 * T ^ 2))).const_mul _
  have hl : Tendsto g (cocompact ℝ) (𝓝 0) := by
    have h := tendsto_rpow_abs_mul_exp_neg_mul_sq_cocompact (by positivity : 0 < 1 / (2 * T ^ 2)) 0
    simp only [Real.rpow_zero, one_mul] at h
    simpa only [mul_zero] using h.const_mul (A * Real.exp ((49 * T) ^ 2))
  refine ⟨g, hg, ?_, hl.mono_left ?_, hl.mono_left ?_⟩
  · intro c hc u
    calc
      _ ≤ A * ((1 + |u|) * Real.exp (48 * |u| - (u / T) ^ 2)) := by
        simpa only [mul_assoc] using hbound c hc u
      _ ≤ A * (Real.exp ((49 * T) ^ 2) * Real.exp (-(1 / (2 * T ^ 2)) * u ^ 2)) :=
        mul_le_mul_of_nonneg_left (height_exp_gaussian_le hT0 u) hA.le
      _ = g u := by dsimp [g]; ring
  · exact atTop_le_cocompact
  · exact atBot_le_cocompact

lemma rotatedKernel_zero (T x u : ℝ) :
    rotatedKernel T x ((0 : ℂ) + (u : ℂ) * I) =
      kernel (fun t : ℝ => SpectralTest.lowTest T (t : ℂ)) x u := by
  have h1 : (1 / 2 : ℂ) + ((0 : ℂ) + (u : ℂ) * I) ≠ 0 := by
    intro h; have := congrArg Complex.re h; norm_num at this
  have h2 : (1 / 2 : ℂ) - ((0 : ℂ) + (u : ℂ) * I) ≠ 0 := by
    intro h; have := congrArg Complex.re h; norm_num at this
  rw [rotatedKernel_eq T x h1 h2]
  have he : -I * ((0 : ℂ) + (u : ℂ) * I) = (u : ℂ) := by ring_nf; simp
  rw [he, kernel]
  congr 2
  push_cast
  rfl

lemma exists_dampedI_interior_bound {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1/2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (τ x : ℝ), 0 < x →
      ‖dampedI (((1-2*δ : ℝ) : ℂ)+I*(τ : ℂ)) x‖ ≤
        C*x^(1-2*δ)*(1+|τ|)^(2*δ)*Real.sqrt (Real.cosh (Real.pi*τ)) /
          ‖(1/2 : ℂ)+I*(τ : ℂ)‖ := by
  obtain ⟨C,hC,hcomp⟩ := GL2InteriorGamma.exists_Gamma_positive_shift (1/2) (3/2) (by norm_num)
  refine ⟨C,hC,?_⟩
  intro τ x hx
  let a : ℝ := 3/2-2*δ
  have ha : 0 < a := by dsimp [a]; linarith
  have hG : 0 < ‖Gamma ((a : ℂ)+I*(τ : ℂ))‖ :=
    norm_pos_iff.mpr (Gamma_ne_zero_of_re_pos (by simpa using ha))
  have hH : 0 < ‖Gamma ((3/2 : ℂ)+I*(τ : ℂ))‖ :=
    norm_pos_iff.mpr (Gamma_ne_zero_of_re_pos (by norm_num))
  have hb := hcomp a (2*δ) τ (by dsimp [a]; linarith) (by dsimp [a]; linarith) (by linarith) (by linarith)
  have he : ((a+2*δ : ℝ) : ℂ)+I*(τ : ℂ) = (3/2 : ℂ)+I*(τ : ℂ) := by dsimp [a]; push_cast; ring
  rw [he] at hb
  have hinv : ‖Gamma ((a : ℂ)+I*(τ : ℂ))‖⁻¹ ≤ C*(1+|τ|)^(2*δ) / ‖Gamma ((3/2 : ℂ)+I*(τ : ℂ))‖ := by
    rw [inv_eq_one_div]
    exact (div_le_div_iff₀ hG hH).mpr (by simpa only [one_mul] using hb)
  have hi := BesselIOrder.norm_dampedAngular_le (ν := ((1-2*δ : ℝ) : ℂ)+I*(τ : ℂ)) (by simp; linarith) x
  have hg : Gamma ((3/2 : ℂ)+I*(τ : ℂ)) =
      ((1/2 : ℂ)+I*(τ : ℂ))*Gamma ((1/2 : ℂ)+I*(τ : ℂ)) := by
    rw [show (3/2 : ℂ)+I*(τ : ℂ) = ((1/2 : ℂ)+I*(τ : ℂ))+1 by ring]
    exact Gamma_add_one _ (LowPlusBessel.half_add_imaginary_ne_zero τ)
  have hn : 0 < ‖(1/2 : ℂ)+I*(τ : ℂ)‖ := norm_pos_iff.mpr (LowPlusBessel.half_add_imaginary_ne_zero τ)
  rw [dampedI_eq,BesselJ.normalization,norm_mul,norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _),Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]
  have he' : (((1-2*δ : ℝ) : ℂ)+I*(τ : ℂ))+1/2 = (a : ℂ)+I*(τ : ℂ) := by dsimp [a]; push_cast; ring
  rw [he']
  simp only [add_re,ofReal_re,mul_re,I_re,ofReal_im,mul_zero,sub_zero,zero_mul,add_zero]
  calc
    _ = ((x/2)^(1-2*δ)*‖Gamma ((a : ℂ)+I*(τ : ℂ))‖⁻¹/Real.sqrt Real.pi)*
        ‖dampedAngular (((1-2*δ : ℝ) : ℂ)+I*(τ : ℂ)) x‖ := by ring
    _ ≤ (x^(1-2*δ)*(C*(1+|τ|)^(2*δ)/‖Gamma ((3/2 : ℂ)+I*(τ : ℂ))‖)/Real.sqrt Real.pi)*Real.pi := by
      gcongr
      all_goals linarith
    _ = _ := by
      rw [hg,norm_mul,BesselJ.norm_Gamma_half_imaginary]
      have hp := Real.sq_sqrt Real.pi_pos.le
      have hc := Real.sqrt_pos.mpr (Real.cosh_pos (Real.pi*τ))
      have hpi := Real.sqrt_pos.mpr Real.pi_pos
      field_simp
      rw [hp]

lemma exists_rotatedKernel_interior_bound {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1/2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (T x : ℝ), 1 ≤ T → 0 < x → ∀ u : ℝ,
      ‖rotatedKernel T x (((1/2-δ : ℝ) : ℂ)+(u : ℂ)*I)‖ ≤
        (C*x^(1-2*δ)/T^2)*(Real.exp (-(u/T)^2)*(1+|u|)^(2+2*δ)) := by
  obtain ⟨C,hC,hJ⟩ := exists_dampedI_interior_bound hδ hδ'
  have hc : 1/2-δ ∈ Ico (0 : ℝ) (1/2) := ⟨by linarith,by linarith⟩
  have hcos := cos_interior_pos hc
  refine ⟨C*2^(2*δ)*(2/Real.cos (Real.pi*(1/2-δ)))*Real.exp (1/4),by positivity,?_⟩
  intro T x hT hx u
  let w : ℂ := ((1/2-δ : ℝ) : ℂ)+(u : ℂ)*I
  have hj : ‖dampedI (2*w) x‖*‖w‖ ≤
      C*x^(1-2*δ)*(1+|2*u|)^(2*δ)*Real.sqrt (Real.cosh (Real.pi*(2*u))) := by
    have he : 2*w = ((1-2*δ : ℝ) : ℂ)+I*((2*u : ℝ) : ℂ) := by dsimp [w]; push_cast; ring
    rw [he]
    calc
      _ ≤ (C*x^(1-2*δ)*(1+|2*u|)^(2*δ)*Real.sqrt (Real.cosh (Real.pi*(2*u))) /
          ‖(1/2 : ℂ)+I*((2*u : ℝ) : ℂ)‖)*‖(1/2 : ℂ)+I*((2*u : ℝ) : ℂ)‖ := by
        exact mul_le_mul (hJ (2*u) x hx) (norm_interior_add_imaginary_le ⟨hc.1,hc.2.le⟩ u) (norm_nonneg _) (by positivity)
      _ = _ := div_mul_cancel₀ _ (norm_ne_zero_iff.mpr (LowPlusBessel.half_add_imaginary_ne_zero (2*u)))
  have hh : (1+|2*u|)^(2*δ) ≤ 2^(2*δ)*(1+|u|)^(2*δ) := by
    rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (by positivity)]
    apply Real.rpow_le_rpow (by positivity) _ (by linarith)
    rw [abs_mul,abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hq := norm_canceledRatio_interior_mul_sqrt_le hc u
  have he := LowPlusBessel.norm_rotated_gaussian_le hT ⟨hc.1,hc.2.le⟩ u
  change ‖rotatedKernel T x w‖ ≤ _
  rw [rotatedKernel,norm_div,norm_mul,norm_mul,norm_mul,norm_mul,
    norm_neg,norm_I,one_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  calc
    _ = (‖dampedI (2*w) x‖*‖w‖*‖LowPlusBessel.canceledRatio w‖)*‖Complex.exp ((w/(T : ℂ))^2)‖/T^2 := by ring
    _ ≤ (C*x^(1-2*δ)*(1+|2*u|)^(2*δ)*(‖LowPlusBessel.canceledRatio w‖*Real.sqrt (Real.cosh (Real.pi*(2*u)))))*
        (Real.exp (1/4)*Real.exp (-(u/T)^2))/T^2 := by
      apply div_le_div_of_nonneg_right _ (sq_nonneg T)
      apply mul_le_mul _ he (norm_nonneg _) (by positivity)
      calc
        _ ≤ (C*x^(1-2*δ)*(1+|2*u|)^(2*δ)*Real.sqrt (Real.cosh (Real.pi*(2*u))))*‖LowPlusBessel.canceledRatio w‖ :=
          mul_le_mul_of_nonneg_right hj (norm_nonneg _)
        _ = _ := by ring
    _ ≤ (C*x^(1-2*δ)*(2^(2*δ)*(1+|u|)^(2*δ))*((2/Real.cos (Real.pi*(1/2-δ)))*(1+|u|)^2))*
        (Real.exp (1/4)*Real.exp (-(u/T)^2))/T^2 := by gcongr
    _ = _ := by
      rw [Real.rpow_add (by positivity : 0 < 1+|u|),Real.rpow_two]
      ring

end DirichletWeylBound.ModifiedIContour
