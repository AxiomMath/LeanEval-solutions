module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CoupledPlusInterior
public import LeanEval.DirichletWeyl.WeylBoundDraft.BesselTransformSmooth

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound.CoupledPlusMixedJets

open Complex MeasureTheory Set Filter Finset BesselTransformSmooth
open scoped Topology ContDiff

lemma norm_falling_strip_le {r : ℝ} (hr : r ∈ Set.Icc 0 1) (τ : ℝ) (k : ℕ) :
    ‖falling ((r : ℂ)+I*(τ : ℂ)) k‖ ≤ (k.factorial : ℝ)*(1+|τ|)^k := by
  induction k with
  | zero => simp [falling_zero]
  | succ k ih =>
    rw [falling_succ,norm_mul]
    have hb : ‖((r : ℂ)+I*(τ : ℂ))-(k : ℂ)‖ ≤ ((k : ℝ)+1)*(1+|τ|) := by
      have h := norm_sub_le ((r : ℂ)+I*(τ : ℂ)) (k : ℂ)
      have ha := norm_add_le (r : ℂ) (I*(τ : ℂ))
      simp only [norm_mul,norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonneg hr.1,Complex.norm_natCast] at h ha
      nlinarith [hr.2,Nat.cast_nonneg (α := ℝ) k,abs_nonneg τ]
    calc
      _ ≤ ((k.factorial : ℝ)*(1+|τ|)^k)*(((k : ℝ)+1)*(1+|τ|)) := by gcongr
      _ = _ := by rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,pow_succ]; ring

lemma norm_poissonJet_le_pi {ν : ℂ} (hν : 0 ≤ ν.re) (k : ℕ) (x : ℝ) :
    ‖poissonJet ν k x‖ ≤ Real.pi := by
  have hb := norm_integral_le_of_norm_le (BesselJ.integrable_weight_norm (ν := 0) (by norm_num))
    (show ∀ᵐ (u : ℝ) ∂volume.restrict (Set.Ioo (-1 : ℝ) 1),
      ‖(I*(u : ℂ))^k*BesselJ.integrand ν x u‖ ≤ (1-u^2)^((0 : ℂ).re-1/2) from by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      apply (norm_poissonJet_integrand_le ν k x hu).trans
      rw [BesselJ.norm_weight _ hu]
      exact Real.rpow_le_rpow_of_exponent_ge (BesselJ.one_sub_sq_pos hu)
        (by nlinarith [sq_nonneg u]) (by simpa using hν))
  simpa only [poissonJet,zero_re,zero_sub,BesselJ.integral_weight_half] using hb

noncomputable def derivativeConstant (k : ℕ) : ℝ :=
  1+∑ j ∈ range (k+1), (k.choose j : ℝ)*(j.factorial : ℝ)

lemma derivativeConstant_pos (k : ℕ) : 0 < derivativeConstant k := by
  unfold derivativeConstant
  positivity

lemma norm_iteratedDeriv_J_strip_le {r : ℝ} (hr : r ∈ Set.Icc 0 1) (τ : ℝ) (k : ℕ)
    {x : ℝ} (hx : 0 < x) :
    x^k*‖iteratedDeriv k (BesselJ.J ((r : ℂ)+I*(τ : ℂ))) x‖ ≤
      derivativeConstant k * (‖BesselJ.normalization ((r : ℂ)+I*(τ : ℂ)) x‖*Real.pi)*(1+|τ|+x)^k := by
  let ν : ℂ := (r : ℂ)+I*(τ : ℂ)
  have hν : -(1/2 : ℝ) < ν.re := by dsimp [ν]; simp; linarith [hr.1]
  have hp : 0 ≤ ν.re := by simpa [ν] using hr.1
  rw [iteratedDeriv_J_eq hν k hx]
  calc
    _ ≤ ∑ j ∈ range (k+1), x^k*‖(k.choose j : ℂ)*jPrefactor ν j x*poissonJet ν (k-j) x‖ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (pow_nonneg hx.le k)
    _ ≤ ∑ j ∈ range (k+1), ((k.choose j : ℝ)*(j.factorial : ℝ)) *
        ((‖BesselJ.normalization ν x‖*Real.pi)*(1+|τ|+x)^k) := by
      apply sum_le_sum
      intro j hj
      have hjk : j ≤ k := Nat.le_of_lt_succ (mem_range.mp hj)
      have hpow : x^k/x^j = x^(k-j) := by rw [pow_sub₀ x hx.ne' hjk,div_eq_mul_inv]
      have hpowers : x^(k-j)*(1+|τ|)^j ≤ (1+|τ|+x)^k := by
        calc
          _ ≤ (1+|τ|+x)^(k-j)*(1+|τ|+x)^j := by
            exact mul_le_mul (pow_le_pow_left₀ hx.le (by linarith [abs_nonneg τ]) _)
              (pow_le_pow_left₀ (by positivity) (by linarith) _) (by positivity) (by positivity)
          _ = _ := by rw [← pow_add,Nat.sub_add_cancel hjk]
      rw [norm_mul,norm_mul,Complex.norm_natCast,jPrefactor_eq _ _ hx,norm_mul,norm_div,
        norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hx]
      calc
        _ ≤ x^k*((k.choose j : ℝ)*(((j.factorial : ℝ)*(1+|τ|)^j/x^j)*‖BesselJ.normalization ν x‖)*Real.pi) := by
          gcongr
          · exact norm_falling_strip_le hr τ j
          · exact norm_poissonJet_le_pi hp (k-j) x
        _ = ((k.choose j : ℝ)*(j.factorial : ℝ))*(‖BesselJ.normalization ν x‖*Real.pi)*
            (x^(k-j)*(1+|τ|)^j) := by rw [← hpow]; ring
        _ ≤ ((k.choose j : ℝ)*(j.factorial : ℝ))*(‖BesselJ.normalization ν x‖*Real.pi)*(1+|τ|+x)^k :=
          mul_le_mul_of_nonneg_left hpowers (by positivity)
        _ = _ := by ring
    _ ≤ derivativeConstant k*((‖BesselJ.normalization ν x‖*Real.pi)*(1+|τ|+x)^k) := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (by unfold derivativeConstant; linarith) (by positivity)
    _ = _ := by ring

lemma exists_normalization_interior_bound {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1/2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (τ x : ℝ), 0 < x →
      ‖BesselJ.normalization (((1-2*δ : ℝ) : ℂ)+I*(τ : ℂ)) x‖*Real.pi ≤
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
  have hg : Gamma ((3/2 : ℂ)+I*(τ : ℂ)) =
      ((1/2 : ℂ)+I*(τ : ℂ))*Gamma ((1/2 : ℂ)+I*(τ : ℂ)) := by
    rw [show (3/2 : ℂ)+I*(τ : ℂ) = ((1/2 : ℂ)+I*(τ : ℂ))+1 by ring]
    exact Gamma_add_one _ (LowPlusBessel.half_add_imaginary_ne_zero τ)
  have hn : 0 < ‖(1/2 : ℂ)+I*(τ : ℂ)‖ := norm_pos_iff.mpr (LowPlusBessel.half_add_imaginary_ne_zero τ)
  rw [BesselJ.normalization,norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _),Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]
  have he' : (((1-2*δ : ℝ) : ℂ)+I*(τ : ℂ))+1/2 = (a : ℂ)+I*(τ : ℂ) := by dsimp [a]; push_cast; ring
  rw [he']
  simp only [add_re,ofReal_re,mul_re,I_re,ofReal_im,mul_zero,sub_zero,zero_mul,add_zero]
  calc
    _ = ((x/2)^(1-2*δ)*‖Gamma ((a : ℂ)+I*(τ : ℂ))‖⁻¹/Real.sqrt Real.pi)*
        Real.pi := by ring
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

noncomputable def kernelFactor (T : ℝ) (w : ℂ) : ℂ :=
  (-I*w)*Complex.exp ((w/(T : ℂ))^2)*LowPlusBessel.canceledRatio w/(T : ℂ)^2

noncomputable def kernelJet (T : ℝ) (k : ℕ) (x : ℝ) (w : ℂ) : ℂ :=
  iteratedDeriv k (BesselJ.J (2*w)) x * kernelFactor T w

lemma kernelJet_zero (T x : ℝ) (w : ℂ) : kernelJet T 0 x w = LowPlusBessel.rotatedKernel T x w := by
  simp only [kernelJet,iteratedDeriv_zero,kernelFactor,LowPlusBessel.rotatedKernel]
  ring

lemma exists_normalization_factor_bound {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1/2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (T x : ℝ), 1 ≤ T → 0 < x → ∀ u : ℝ,
      (‖BesselJ.normalization (2*(((1/2-δ : ℝ) : ℂ)+(u : ℂ)*I)) x‖*Real.pi)*
        ‖kernelFactor T (((1/2-δ : ℝ) : ℂ)+(u : ℂ)*I)‖ ≤
      (C*x^(1-2*δ)/T^2)*(Real.exp (-(u/T)^2)*(1+|u|)^(2+2*δ)) := by
  obtain ⟨C,hC,hN⟩ := exists_normalization_interior_bound hδ hδ'
  have hc : 1/2-δ ∈ Set.Ico (0 : ℝ) (1/2) := ⟨by linarith,by linarith⟩
  have hcos := CoupledPlusInterior.cos_interior_pos hc
  refine ⟨C*2^(2*δ)*(2/Real.cos (Real.pi*(1/2-δ)))*Real.exp (1/4),by positivity,?_⟩
  intro T x hT hx u
  let w : ℂ := ((1/2-δ : ℝ) : ℂ)+(u : ℂ)*I
  have hj : (‖BesselJ.normalization (2*w) x‖*Real.pi)*‖w‖ ≤
      C*x^(1-2*δ)*(1+|2*u|)^(2*δ)*Real.sqrt (Real.cosh (Real.pi*(2*u))) := by
    have he : 2*w = ((1-2*δ : ℝ) : ℂ)+I*((2*u : ℝ) : ℂ) := by dsimp [w]; push_cast; ring
    rw [he]
    calc
      _ ≤ (C*x^(1-2*δ)*(1+|2*u|)^(2*δ)*Real.sqrt (Real.cosh (Real.pi*(2*u))) /
          ‖(1/2 : ℂ)+I*((2*u : ℝ) : ℂ)‖)*‖(1/2 : ℂ)+I*((2*u : ℝ) : ℂ)‖ := by
        exact mul_le_mul (hN (2*u) x hx) (CoupledPlusInterior.norm_interior_add_imaginary_le ⟨hc.1,hc.2.le⟩ u) (norm_nonneg _) (by positivity)
      _ = _ := div_mul_cancel₀ _ (norm_ne_zero_iff.mpr (LowPlusBessel.half_add_imaginary_ne_zero (2*u)))
  have hh : (1+|2*u|)^(2*δ) ≤ 2^(2*δ)*(1+|u|)^(2*δ) := by
    rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (by positivity)]
    apply Real.rpow_le_rpow (by positivity) _ (by linarith)
    rw [abs_mul,abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hq := CoupledPlusInterior.norm_canceledRatio_interior_mul_sqrt_le hc u
  have he := LowPlusBessel.norm_rotated_gaussian_le hT ⟨hc.1,hc.2.le⟩ u
  change (‖BesselJ.normalization (2*w) x‖*Real.pi)*‖kernelFactor T w‖ ≤ _
  rw [kernelFactor,norm_div,norm_mul,norm_mul,norm_mul,norm_neg,norm_I,one_mul,
    norm_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  calc
    _ = ((‖BesselJ.normalization (2*w) x‖*Real.pi)*‖w‖*‖LowPlusBessel.canceledRatio w‖)*‖Complex.exp ((w/(T : ℂ))^2)‖/T^2 := by ring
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

lemma exists_kernelJet_bound {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1/2) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (T x : ℝ), 1 ≤ T → 0 < x → ∀ u : ℝ,
      x^k*‖kernelJet T k x (((1/2-δ : ℝ) : ℂ)+(u : ℂ)*I)‖ ≤
        (C*x^(1-2*δ)/T^2)*(Real.exp (-(u/T)^2)*(1+|u|)^(2+2*δ)*(1+|u|+x)^k) := by
  obtain ⟨C,hC,hb⟩ := exists_normalization_factor_bound hδ hδ'
  have hD := derivativeConstant_pos k
  refine ⟨derivativeConstant k*2^k*C,mul_pos (mul_pos (derivativeConstant_pos k) (by positivity)) hC,?_⟩
  intro T x hT hx u
  let w : ℂ := ((1/2-δ : ℝ) : ℂ)+(u : ℂ)*I
  have he : 2*w = ((1-2*δ : ℝ) : ℂ)+I*((2*u : ℝ) : ℂ) := by dsimp [w]; push_cast; ring
  have hj := norm_iteratedDeriv_J_strip_le (r := 1-2*δ) ⟨by linarith,by linarith⟩ (2*u) k hx
  rw [← he] at hj
  have hp : (1+|2*u|+x)^k ≤ 2^k*(1+|u|+x)^k := by
    rw [← mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    rw [abs_mul,abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  change x^k*‖kernelJet T k x w‖ ≤ _
  rw [kernelJet,norm_mul]
  calc
    _ = (x^k*‖iteratedDeriv k (BesselJ.J (2*w)) x‖)*‖kernelFactor T w‖ := by ring
    _ ≤ (derivativeConstant k*(‖BesselJ.normalization (2*w) x‖*Real.pi)*(1+|2*u|+x)^k)*‖kernelFactor T w‖ :=
      mul_le_mul_of_nonneg_right hj (norm_nonneg _)
    _ = derivativeConstant k*((‖BesselJ.normalization (2*w) x‖*Real.pi)*‖kernelFactor T w‖)*(1+|2*u|+x)^k := by ring
    _ ≤ derivativeConstant k*((C*x^(1-2*δ)/T^2)*(Real.exp (-(u/T)^2)*(1+|u|)^(2+2*δ)))*(2^k*(1+|u|+x)^k) := by
      apply mul_le_mul _ hp (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_left (hb T x hT hx u) (derivativeConstant_pos k).le
    _ = _ := by ring

lemma continuous_normalization_order {x : ℝ} (hx : 0 < x) :
    Continuous (fun ν : ℂ => BesselJ.normalization ν x) := by
  have hc : Continuous (fun ν : ℂ => ((x/2 : ℝ) : ℂ)^ν) :=
    continuous_id.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr (by positivity)))
  have hg := Complex.differentiable_one_div_Gamma.continuous.comp
    (by fun_prop : Continuous (fun ν : ℂ => ν+1/2))
  convert (hc.mul hg).div_const (Real.sqrt Real.pi : ℂ) using 1
  funext ν
  simp only [BesselJ.normalization,Function.comp_def,Pi.mul_apply,div_eq_mul_inv,mul_inv_rev]
  ring

lemma continuous_poissonJet_line {r : ℝ} (hr : 0 ≤ r) (k : ℕ) (x : ℝ) :
    Continuous (fun τ : ℝ => poissonJet ((r : ℂ)+I*(τ : ℂ)) k x) := by
  apply continuous_of_dominated (bound := fun u : ℝ => (1-u^2)^(-(1/2 : ℝ)))
  · intro τ
    exact (integrable_poissonJet_integrand (ν := (r : ℂ)+I*(τ : ℂ)) (by simp; linarith) k x).aestronglyMeasurable
  · intro τ
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    apply (norm_poissonJet_integrand_le ((r : ℂ)+I*(τ : ℂ)) k x hu).trans
    rw [BesselJ.norm_weight _ hu]
    apply Real.rpow_le_rpow_of_exponent_ge (BesselJ.one_sub_sq_pos hu) (by nlinarith [sq_nonneg u])
    simp
    exact hr
  · simpa only [IntegrableOn,zero_re,zero_sub] using BesselJ.integrable_weight_norm (ν := 0) (by norm_num)
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    apply Continuous.const_mul
    apply Continuous.const_mul
    exact (by fun_prop : Continuous (fun τ : ℝ => (r : ℂ)+I*(τ : ℂ)-1/2)).const_cpow
      (Or.inl (Complex.ofReal_ne_zero.mpr (BesselJ.one_sub_sq_pos hu).ne'))

lemma continuous_iteratedDeriv_J_line {r : ℝ} (hr : 0 ≤ r) (k : ℕ) {x : ℝ} (hx : 0 < x) :
    Continuous (fun τ : ℝ => iteratedDeriv k (BesselJ.J ((r : ℂ)+I*(τ : ℂ))) x) := by
  have he (τ : ℝ) := iteratedDeriv_J_eq (ν := (r : ℂ)+I*(τ : ℂ)) (by simp; linarith) k hx
  simp_rw [he]
  apply continuous_finsetSum
  intro j hj
  apply Continuous.mul _ (continuous_poissonJet_line hr (k-j) x)
  apply Continuous.const_mul
  simp_rw [jPrefactor_eq _ _ hx]
  apply Continuous.mul _ ((continuous_normalization_order hx).comp (by fun_prop))
  apply Continuous.div_const
  unfold falling
  fun_prop

noncomputable def line (δ u : ℝ) : ℂ := ((1/2-δ : ℝ) : ℂ)+(u : ℂ)*I

lemma order_line (δ u : ℝ) : 2*line δ u = ((1-2*δ : ℝ) : ℂ)+I*((2*u : ℝ) : ℂ) := by
  unfold line
  push_cast
  ring

lemma continuous_kernelJet {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1/2) (T : ℝ) (k : ℕ) {x : ℝ} (hx : 0 < x) :
    Continuous (fun u : ℝ => kernelJet T k x (line δ u)) := by
  unfold kernelJet
  simp_rw [order_line]
  apply Continuous.mul ((continuous_iteratedDeriv_J_line (by linarith : 0 ≤ 1-2*δ) k hx).comp (by fun_prop))
  unfold kernelFactor LowPlusBessel.canceledRatio line
  apply Continuous.div_const
  apply Continuous.mul
  · fun_prop
  · apply Continuous.div_const
    apply Continuous.mul
    · apply continuous_iff_continuousAt.mpr
      intro u
      apply ContinuousAt.comp
      · exact (LowPlusBessel.differentiableAt_Gamma_of_re_pos (by simp; linarith)).continuousAt
      · fun_prop
    · apply continuous_iff_continuousAt.mpr
      intro u
      apply ContinuousAt.comp
      · exact (LowPlusBessel.differentiableAt_Gamma_of_re_pos (by simp; linarith)).continuousAt
      · fun_prop

lemma hasDerivAt_kernelJet {δ : ℝ} (hδ' : δ < 1/2) (T : ℝ) (k : ℕ) {x : ℝ} (hx : 0 < x) (u : ℝ) :
    HasDerivAt (fun x => kernelJet T k x (line δ u)) (kernelJet T (k+1) x (line δ u)) x := by
  apply HasDerivAt.mul_const
  exact hasDerivAt_iteratedDeriv (BesselSmooth.contDiffOn_J (ν := 2*line δ u) (by simp [line]; linarith)) k hx

lemma integrable_gaussian_height_nat (n : ℕ) :
    Integrable (fun v : ℝ => Real.exp (-v^2)*(1+|v|)^n) := by
  have hm : AllPolynomialMoments (fun v : ℝ => (Real.exp (-v^2) : ℂ)) := by
    apply allPolynomialMoments_of_monomials
    intro k
    simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),one_mul,neg_one_mul]
      using SpectralTest.integrable_abs_pow_gaussian (a := 1) zero_lt_one k
  simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)] using hm n

noncomputable def envelope (T x p : ℝ) (k : ℕ) (u : ℝ) : ℝ :=
  Real.exp (-(u/T)^2)*(1+|u|)^p*(1+|u|+x)^k

lemma envelope_nonneg {x : ℝ} (hx : 0 ≤ x) (T p : ℝ) (k : ℕ) (u : ℝ) : 0 ≤ envelope T x p k u := by
  unfold envelope
  positivity

lemma exists_envelope_moment {p : ℝ} (hp0 : 0 ≤ p) (hp3 : p ≤ 3) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (T x : ℝ), 1 ≤ T → 0 < x →
      Integrable (envelope T x p k) ∧ (∫ u : ℝ, envelope T x p k u) ≤ C*T^(p+1)*(T+x)^k := by
  let M : ℝ := ∫ v : ℝ, Real.exp (-v^2)*(1+|v|)^(k+3)
  refine ⟨|M|+1,by positivity,?_⟩
  intro T x hT hx
  have hT0 : 0 < T := by linarith
  have hscale (v : ℝ) : envelope T x p k (T*v) ≤
      (T^p*(T+x)^k)*(Real.exp (-v^2)*(1+|v|)^(k+3)) := by
    have hh : 1+|T*v| ≤ T*(1+|v|) := by rw [abs_mul,abs_of_pos hT0]; nlinarith [abs_nonneg v]
    have hhx : 1+|T*v|+x ≤ (T+x)*(1+|v|) := by nlinarith [mul_nonneg hx.le (abs_nonneg v)]
    have hpow : (1+|v|)^p*(1+|v|)^k ≤ (1+|v|)^(k+3) := by
      rw [← Real.rpow_natCast (1+|v|) k,← Real.rpow_add (by positivity)]
      have h := Real.rpow_le_rpow_of_exponent_le (show 1 ≤ 1+|v| from le_add_of_nonneg_right (abs_nonneg v)) (show p+(k : ℝ) ≤ ((k+3 : ℕ) : ℝ) by push_cast; linarith)
      simpa only [Real.rpow_natCast] using h
    unfold envelope
    rw [mul_div_cancel_left₀ v hT0.ne']
    calc
      _ ≤ Real.exp (-v^2)*(T*(1+|v|))^p*((T+x)*(1+|v|))^k := by
        exact mul_le_mul (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hh hp0) (Real.exp_pos _).le)
          (pow_le_pow_left₀ (by positivity) hhx k) (by positivity) (by positivity)
      _ = (T^p*(T+x)^k*Real.exp (-v^2))*((1+|v|)^p*(1+|v|)^k) := by
        rw [Real.mul_rpow hT0.le (by positivity),mul_pow]
        ring
      _ ≤ (T^p*(T+x)^k*Real.exp (-v^2))*(1+|v|)^(k+3) := mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = _ := by ring
  have hsi : Integrable (fun v : ℝ => envelope T x p k (T*v)) := by
    apply ((integrable_gaussian_height_nat (k+3)).const_mul (T^p*(T+x)^k)).mono' (by unfold envelope; fun_prop)
    exact Eventually.of_forall (fun v => by rw [Real.norm_eq_abs,abs_of_nonneg (envelope_nonneg hx.le T p k _)]; exact hscale v)
  have hi : Integrable (envelope T x p k) := (integrable_comp_mul_left_iff _ hT0.ne').mp hsi
  refine ⟨hi,?_⟩
  rw [SpectralTestMoments.integral_affine (envelope T x p k) hT0 0]
  simp only [add_zero]
  calc
    _ ≤ T*∫ v : ℝ, (T^p*(T+x)^k)*(Real.exp (-v^2)*(1+|v|)^(k+3)) :=
      mul_le_mul_of_nonneg_left (integral_mono hsi ((integrable_gaussian_height_nat (k+3)).const_mul _) hscale) hT0.le
    _ = T*((T^p*(T+x)^k)*M) := by rw [integral_const_mul]
    _ ≤ T*((T^p*(T+x)^k)*(|M|+1)) := by gcongr; exact (le_abs_self M).trans (by linarith)
    _ = _ := by rw [Real.rpow_add hT0,Real.rpow_one]; ring

noncomputable def jetIntegrand {q : ℕ} (χ : DirichletCharacter ℂ q) (δ : ℝ) (k l m : ℕ)
    (T y₁ y₂ x u : ℝ) : ℂ :=
  kernelJet T k x (line δ u)*GL2ComplexWeight.scaledJet χ 1 l (-I*line δ u) y₁ *
    GL2ComplexWeight.scaledJet χ 2 m (-I*line δ u) y₂

noncomputable def jet {q : ℕ} (χ : DirichletCharacter ℂ q) (δ : ℝ) (k l m : ℕ)
    (T y₁ y₂ x : ℝ) : ℂ := (2*I)*∫ u : ℝ, jetIntegrand χ δ k l m T y₁ y₂ x u

lemma continuous_scaledJet_line {q : ℕ} (χ : DirichletCharacter ℂ q) (j : ℕ) (hj : 1 ≤ j) (k : ℕ)
    {δ y : ℝ} (hδ : 0 < δ) (hδ' : δ < 1/2) (hy : 0 < y) :
    Continuous (fun u : ℝ => GL2ComplexWeight.scaledJet χ j k (-I*line δ u) y) := by
  apply continuous_iff_continuousAt.mpr
  intro u
  have hw : (line δ u).re ∈ Set.Icc 0 (1/2-δ) := by simp [line]; linarith
  exact (GL2ComplexWeight.differentiableAt_scaledJet χ j hj k
    (GL2InteriorWeight.closedStrip_subset hδ (CoupledPlusInterior.rotated_mem_closedStrip hw)) hy).continuousAt.comp (f := fun v : ℝ => -I*line δ v) (x := u) (by unfold line; fun_prop)

lemma continuous_jetIntegrand {q : ℕ} (χ : DirichletCharacter ℂ q) (k l m : ℕ) (T : ℝ)
    {δ y₁ y₂ x : ℝ} (hδ : 0 < δ) (hδ' : δ < 1/2) (hy₁ : 0 < y₁) (hy₂ : 0 < y₂) (hx : 0 < x) :
    Continuous (jetIntegrand χ δ k l m T y₁ y₂ x) :=
  ((continuous_kernelJet hδ hδ' T k hx).mul (continuous_scaledJet_line χ 1 (by norm_num) l hδ hδ' hy₁)).mul
    (continuous_scaledJet_line χ 2 (by norm_num) m hδ hδ' hy₂)

lemma exists_jetIntegrand_bound {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1/2) (k l m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (T y₁ y₂ x : ℝ),
      1 ≤ T → 0 < y₁ → 0 < y₂ → 0 < x → ∀ u : ℝ,
      x^k*‖jetIntegrand χ δ k l m T y₁ y₂ x u‖ ≤
        (C*x^(1-2*δ)/T^2)*envelope T x (2+2*δ) k u := by
  obtain ⟨C,hC,hb⟩ := exists_kernelJet_bound hδ hδ' k
  obtain ⟨C₁,hC₁,hb₁⟩ := CoupledPlusInterior.exists_scaledJet_bound hδ hδ' 1 (by norm_num) l
  obtain ⟨C₂,hC₂,hb₂⟩ := CoupledPlusInterior.exists_scaledJet_bound hδ hδ' 2 (by norm_num) m
  refine ⟨C*C₁*C₂,by positivity,?_⟩
  intro q χ T y₁ y₂ x hT hy₁ hy₂ hx u
  have hw : (line δ u).re ∈ Set.Icc 0 (1/2-δ) := by simp [line]; linarith
  have hz := CoupledPlusInterior.rotated_mem_closedStrip hw
  rw [jetIntegrand,norm_mul,norm_mul]
  calc
    _ = (x^k*‖kernelJet T k x (line δ u)‖)*‖GL2ComplexWeight.scaledJet χ 1 l (-I*line δ u) y₁‖*
        ‖GL2ComplexWeight.scaledJet χ 2 m (-I*line δ u) y₂‖ := by ring
    _ ≤ ((C*x^(1-2*δ)/T^2)*envelope T x (2+2*δ) k u)*C₁*C₂ := by
      apply mul_le_mul _ (hb₂ χ _ hz y₂ hy₂) (norm_nonneg _) (by unfold envelope; positivity)
      exact mul_le_mul (hb T x hT hx u) (hb₁ χ _ hz y₁ hy₁) (norm_nonneg _) (by unfold envelope; positivity)
    _ = _ := by ring

lemma exists_local_majorant {q : ℕ} (χ : DirichletCharacter ℂ q) (k l m : ℕ)
    {δ T y₁ y₂ a b : ℝ} (hδ : 0 < δ) (hδ' : δ < 1/2) (hT : 1 ≤ T)
    (hy₁ : 0 < y₁) (hy₂ : 0 < y₂) (ha : 0 < a) (hb : 0 < b) :
    ∃ g : ℝ → ℝ, Integrable g ∧ ∀ z ∈ Set.Icc a b, ∀ u : ℝ,
      ‖jetIntegrand χ δ k l m T y₁ y₂ z u‖ ≤ g u := by
  obtain ⟨C,hC,hbnd⟩ := exists_jetIntegrand_bound hδ hδ' k l m
  obtain ⟨M,hM,hm⟩ := exists_envelope_moment (p := 2+2*δ) (by linarith) (by linarith) k
  refine ⟨fun u => ((C*b^(1-2*δ)/T^2)/a^k)*envelope T b (2+2*δ) k u,((hm T b hT hb).1).const_mul _,?_⟩
  intro z hz u
  have hz0 : 0 < z := ha.trans_le hz.1
  have hen : envelope T z (2+2*δ) k u ≤ envelope T b (2+2*δ) k u := by
    unfold envelope
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith [hz.2]) k) (by positivity)
  have h : ‖jetIntegrand χ δ k l m T y₁ y₂ z u‖*a^k ≤
      (C*b^(1-2*δ)/T^2)*envelope T b (2+2*δ) k u := by
    calc
      _ ≤ z^k*‖jetIntegrand χ δ k l m T y₁ y₂ z u‖ := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha.le hz.1 k) (norm_nonneg _)
      _ ≤ (C*z^(1-2*δ)/T^2)*envelope T z (2+2*δ) k u := hbnd χ T y₁ y₂ z hT hy₁ hy₂ hz0 u
      _ ≤ _ := by
        apply mul_le_mul _ hen (envelope_nonneg hz0.le T _ k u) (by positivity)
        gcongr
        all_goals linarith [hz.2]
  have hd := (le_div_iff₀ (pow_pos ha k)).mpr h
  refine hd.trans_eq ?_
  ring

lemma integrable_jetIntegrand {q : ℕ} (χ : DirichletCharacter ℂ q) (k l m : ℕ)
    {δ T y₁ y₂ x : ℝ} (hδ : 0 < δ) (hδ' : δ < 1/2) (hT : 1 ≤ T)
    (hy₁ : 0 < y₁) (hy₂ : 0 < y₂) (hx : 0 < x) :
    Integrable (jetIntegrand χ δ k l m T y₁ y₂ x) := by
  obtain ⟨g,hg,hb⟩ := exists_local_majorant χ k l m hδ hδ' hT hy₁ hy₂ hx hx
  exact hg.mono' (continuous_jetIntegrand χ k l m T hδ hδ' hy₁ hy₂ hx).aestronglyMeasurable
    (Eventually.of_forall (hb x ⟨le_rfl,le_rfl⟩))

lemma hasDerivAt_jetIntegrand {q : ℕ} (χ : DirichletCharacter ℂ q) (k l m : ℕ) (T y₁ y₂ : ℝ)
    {δ x : ℝ} (hδ' : δ < 1/2) (hx : 0 < x) (u : ℝ) :
    HasDerivAt (fun x => jetIntegrand χ δ k l m T y₁ y₂ x u)
      (jetIntegrand χ δ (k+1) l m T y₁ y₂ x u) x :=
  ((hasDerivAt_kernelJet hδ' T k hx u).mul_const _).mul_const _

lemma hasDerivAt_jet {q : ℕ} (χ : DirichletCharacter ℂ q) (k l m : ℕ)
    {δ T y₁ y₂ x : ℝ} (hδ : 0 < δ) (hδ' : δ < 1/2) (hT : 1 ≤ T)
    (hy₁ : 0 < y₁) (hy₂ : 0 < y₂) (hx : 0 < x) :
    HasDerivAt (fun x => jet χ δ k l m T y₁ y₂ x) (jet χ δ (k+1) l m T y₁ y₂ x) x := by
  have hn : Set.Ioo (x/2) (2*x) ∈ 𝓝 x := Ioo_mem_nhds (by linarith) (by linarith)
  obtain ⟨g,hg,hb⟩ := exists_local_majorant χ (k+1) l m hδ hδ' hT hy₁ hy₂ (by positivity : 0 < x/2) (by positivity : 0 < 2*x)
  have hm : ∀ᶠ z in 𝓝 x, AEStronglyMeasurable (jetIntegrand χ δ k l m T y₁ y₂ z) volume := by
    filter_upwards [hn] with z hz
    exact (continuous_jetIntegrand χ k l m T hδ hδ' hy₁ hy₂ (lt_trans (by positivity) hz.1)).aestronglyMeasurable
  have hb' : ∀ᵐ u : ℝ, ∀ z ∈ Set.Ioo (x/2) (2*x), ‖jetIntegrand χ δ (k+1) l m T y₁ y₂ z u‖ ≤ g u :=
    Eventually.of_forall (fun u z hz => hb z ⟨hz.1.le,hz.2.le⟩ u)
  have hd : ∀ᵐ u : ℝ, ∀ z ∈ Set.Ioo (x/2) (2*x), HasDerivAt
      (fun x => jetIntegrand χ δ k l m T y₁ y₂ x u) (jetIntegrand χ δ (k+1) l m T y₁ y₂ z u) z :=
    Eventually.of_forall (fun u z hz => hasDerivAt_jetIntegrand χ k l m T y₁ y₂ hδ' (lt_trans (by positivity) hz.1) u)
  exact ((hasDerivAt_integral_of_dominated_loc_of_deriv_le hn hm
    (integrable_jetIntegrand χ k l m hδ hδ' hT hy₁ hy₂ hx)
    (continuous_jetIntegrand χ (k+1) l m T hδ hδ' hy₁ hy₂ hx).aestronglyMeasurable hb' hg hd).2).const_mul (2*I)

lemma jet_zero_eq {q : ℕ} (χ : DirichletCharacter ℂ q) (l m : ℕ)
    {δ T y₁ y₂ x : ℝ} (hδ : 0 < δ) (hδ' : δ < 1/2) (hT : 1 ≤ T)
    (hy₁ : 0 < y₁) (hy₂ : 0 < y₂) (hx : 0 < x) :
    jet χ δ 0 l m T y₁ y₂ x = (y₁ : ℂ)^l*(y₂ : ℂ)^m*CoupledPlusInterior.realJet χ l m T y₁ y₂ x := by
  have h := CoupledPlusInterior.normalized_realJet_eq_shift χ l m hδ hδ' hT hx hy₁ hy₂
  simpa only [jet,jetIntegrand,kernelJet_zero,line,CoupledPlusInterior.rotatedJet,VerticalContour.verticalIntegral] using h.symm

/-- Ordinary x differentiation of the actual prior mixed-y spectral integral equals the differentiated shifted integral. -/
lemma normalized_iteratedDeriv_realJet {q : ℕ} (χ : DirichletCharacter ℂ q) (k l m : ℕ)
    {δ T y₁ y₂ x : ℝ} (hδ : 0 < δ) (hδ' : δ < 1/2) (hT : 1 ≤ T)
    (hy₁ : 0 < y₁) (hy₂ : 0 < y₂) (hx : 0 < x) :
    (y₁ : ℂ)^l*(y₂ : ℂ)^m*iteratedDeriv k (fun x => CoupledPlusInterior.realJet χ l m T y₁ y₂ x) x =
      jet χ δ k l m T y₁ y₂ x := by
  have he : (fun z => (y₁ : ℂ)^l*(y₂ : ℂ)^m*CoupledPlusInterior.realJet χ l m T y₁ y₂ z) =ᶠ[𝓝 x]
      (fun z => jet χ δ 0 l m T y₁ y₂ z) := by
    filter_upwards [Ioi_mem_nhds hx] with z hz
    exact (jet_zero_eq χ l m hδ hδ' hT hy₁ hy₂ hz).symm
  have h := CoupledPlusInterior.iteratedDeriv_sequence (fun k z => jet χ δ k l m T y₁ y₂ z)
    (fun k z hz => hasDerivAt_jet χ k l m hδ hδ' hT hy₁ hy₂ hz) k hx
  rw [← he.iteratedDeriv_eq] at h
  simpa only [iteratedDeriv_const_mul_field] using h

lemma normalized_iteratedDeriv_transform {q : ℕ} (χ : DirichletCharacter ℂ q) (k l m : ℕ)
    {δ T y₁ y₂ x : ℝ} (hδ : 0 < δ) (hδ' : δ < 1/2) (hT : 1 ≤ T)
    (hy₁ : 0 < y₁) (hy₂ : 0 < y₂) (hx : 0 < x) :
    (y₁ : ℂ)^l*(y₂ : ℂ)^m*iteratedDeriv k (fun x => iteratedDeriv m (fun y₂ =>
      iteratedDeriv l (fun y₁ => CoupledPlusInterior.transform χ T y₁ y₂ x) y₁) y₂) x =
        jet χ δ k l m T y₁ y₂ x := by
  have he : (fun z => iteratedDeriv m (fun y₂ => iteratedDeriv l (fun y₁ => CoupledPlusInterior.transform χ T y₁ y₂ z) y₁) y₂) =ᶠ[𝓝 x]
      (fun z => CoupledPlusInterior.realJet χ l m T y₁ y₂ z) := by
    filter_upwards [Ioi_mem_nhds hx] with z hz
    exact CoupledPlusInterior.iteratedDeriv_transform_mixed χ l m hT hz hy₁ hy₂
  rw [he.iteratedDeriv_eq]
  exact normalized_iteratedDeriv_realJet χ k l m hδ hδ' hT hy₁ hy₂ hx

lemma exists_jet_bound {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1/2) (k l m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (T y₁ y₂ x : ℝ),
      1 ≤ T → 0 < y₁ → 0 < y₂ → 0 < x →
      x^k*‖jet χ δ k l m T y₁ y₂ x‖ ≤ C*x^(1-2*δ)*T^(1+2*δ)*(T+x)^k := by
  obtain ⟨C,hC,hb⟩ := exists_jetIntegrand_bound hδ hδ' k l m
  obtain ⟨M,hM,hm⟩ := exists_envelope_moment (p := 2+2*δ) (by linarith) (by linarith) k
  refine ⟨2*C*M,by positivity,?_⟩
  intro q χ T y₁ y₂ x hT hy₁ hy₂ hx
  have hT0 : 0 < T := by linarith
  have hi := integrable_jetIntegrand χ k l m hδ hδ' hT hy₁ hy₂ hx
  obtain ⟨henv,hm⟩ := hm T x hT hx
  have hb' : x^k*‖∫ u : ℝ, jetIntegrand χ δ k l m T y₁ y₂ x u‖ ≤
      C*M*x^(1-2*δ)*T^(1+2*δ)*(T+x)^k := by
    calc
      _ ≤ x^k*(∫ u : ℝ, ‖jetIntegrand χ δ k l m T y₁ y₂ x u‖) :=
        mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (pow_nonneg hx.le k)
      _ = ∫ u : ℝ, x^k*‖jetIntegrand χ δ k l m T y₁ y₂ x u‖ := (integral_const_mul _ _).symm
      _ ≤ ∫ u : ℝ, (C*x^(1-2*δ)/T^2)*envelope T x (2+2*δ) k u :=
        integral_mono (hi.norm.const_mul _) (henv.const_mul _) (hb χ T y₁ y₂ x hT hy₁ hy₂ hx)
      _ = (C*x^(1-2*δ)/T^2)*(∫ u : ℝ, envelope T x (2+2*δ) k u) := integral_const_mul _ _
      _ ≤ (C*x^(1-2*δ)/T^2)*(M*T^((2+2*δ)+1)*(T+x)^k) := mul_le_mul_of_nonneg_left hm (by positivity)
      _ = _ := by
        rw [show (2+2*δ)+1 = (1+2*δ)+2 by ring,Real.rpow_add hT0,Real.rpow_two]
        field_simp
  rw [jet,norm_mul]
  norm_num only [norm_mul,norm_ofNat,norm_I,mul_one]
  calc
    _ = 2*(x^k*‖∫ u : ℝ, jetIntegrand χ δ k l m T y₁ y₂ x u‖) := by ring
    _ ≤ 2*(C*M*x^(1-2*δ)*T^(1+2*δ)*(T+x)^k) := mul_le_mul_of_nonneg_left hb' (by norm_num)
    _ = _ := by ring

/-- Full normalized ordinary mixed derivatives of the original coupled plus transform. -/
theorem exists_mixed_derivative_bound {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1/2) (k l m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (T y₁ y₂ x : ℝ),
      1 ≤ T → 0 < y₁ → 0 < y₂ → 0 < x →
      x^k*y₁^l*y₂^m*‖iteratedDeriv k (fun x => iteratedDeriv m (fun y₂ =>
        iteratedDeriv l (fun y₁ => CoupledPlusInterior.transform χ T y₁ y₂ x) y₁) y₂) x‖ ≤
          C*x^(1-2*δ)*T^(1+2*δ)*(T+x)^k := by
  obtain ⟨C,hC,hb⟩ := exists_jet_bound hδ hδ' k l m
  refine ⟨C,hC,?_⟩
  intro q χ T y₁ y₂ x hT hy₁ hy₂ hx
  have he := congrArg norm (normalized_iteratedDeriv_transform χ k l m hδ hδ' hT hy₁ hy₂ hx)
  simp only [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hy₁,abs_of_pos hy₂] at he
  calc
    _ = x^k*‖jet χ δ k l m T y₁ y₂ x‖ := by rw [← he]; ring
    _ ≤ _ := hb χ T y₁ y₂ x hT hy₁ hy₂ hx

/-- In particular the first x derivative, and each successive ordinary derivative, exists at every positive argument. -/
lemma hasDerivAt_mixed_transform {q : ℕ} (χ : DirichletCharacter ℂ q) (k l m : ℕ)
    {δ T y₁ y₂ x : ℝ} (hδ : 0 < δ) (hδ' : δ < 1/2) (hT : 1 ≤ T)
    (hy₁ : 0 < y₁) (hy₂ : 0 < y₂) (hx : 0 < x) :
    HasDerivAt (fun x => iteratedDeriv k (fun x => iteratedDeriv m (fun y₂ =>
      iteratedDeriv l (fun y₁ => CoupledPlusInterior.transform χ T y₁ y₂ x) y₁) y₂) x)
      (iteratedDeriv (k+1) (fun x => iteratedDeriv m (fun y₂ =>
        iteratedDeriv l (fun y₁ => CoupledPlusInterior.transform χ T y₁ y₂ x) y₁) y₂) x) x := by
  have hc : (y₁ : ℂ)^l*(y₂ : ℂ)^m ≠ 0 := mul_ne_zero
    (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hy₁.ne')) (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hy₂.ne'))
  have he (j : ℕ) {z : ℝ} (hz : 0 < z) :
      iteratedDeriv j (fun x => iteratedDeriv m (fun y₂ =>
        iteratedDeriv l (fun y₁ => CoupledPlusInterior.transform χ T y₁ y₂ x) y₁) y₂) z =
          jet χ δ j l m T y₁ y₂ z/((y₁ : ℂ)^l*(y₂ : ℂ)^m) := by
    apply (eq_div_iff hc).mpr
    rw [mul_comm]
    exact normalized_iteratedDeriv_transform χ j l m hδ hδ' hT hy₁ hy₂ hz
  rw [he (k+1) hx]
  apply ((hasDerivAt_jet χ k l m hδ hδ' hT hy₁ hy₂ hx).div_const _).congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hx] with z hz
  exact he k hz

lemma exists_first_derivative_bound {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1/2) (l m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (T y₁ y₂ x : ℝ),
      1 ≤ T → 0 < y₁ → 0 < y₂ → 0 < x →
      x*y₁^l*y₂^m*‖deriv (fun x => iteratedDeriv m (fun y₂ =>
        iteratedDeriv l (fun y₁ => CoupledPlusInterior.transform χ T y₁ y₂ x) y₁) y₂) x‖ ≤
          C*x^(1-2*δ)*T^(1+2*δ)*(T+x) := by
  simpa only [pow_one,iteratedDeriv_one] using exists_mixed_derivative_bound hδ hδ' 1 l m

end DirichletWeylBound.CoupledPlusMixedJets
