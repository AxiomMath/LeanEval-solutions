module

public import LeanEval.DirichletWeyl.WeylBoundDraft.BesselI
public import LeanEval.DirichletWeyl.WeylBoundDraft.CoupledPlusMixedJets

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound.BesselISmooth

open Complex MeasureTheory Set Filter Finset BesselI BesselTransformSmooth CoupledPlusMixedJets
open scoped Topology ContDiff

lemma contDiffOn_besseli_finite (n : ℕ) {ν : ℂ} (hν : -(1/2 : ℝ) < ν.re) :
    ContDiffOn ℝ n (besseli ν) (Ioi 0) := by
  have hn : ContDiffOn ℝ n (BesselJ.normalization ν) (Ioi 0) := by
    rw [← jPrefactor_zero]
    exact contDiffOn_sequence (jPrefactor ν) (fun k x hx => hasDerivAt_jPrefactor ν k hx) n 0
  have hi := contDiffOn_sequence (fun k => angularIntegral k ν)
    (fun k x _ => hasDerivAt_angularIntegral k hν x) n 0
  exact hn.mul hi

lemma contDiffOn_besseli {ν : ℂ} (hν : -(1/2 : ℝ) < ν.re) :
    ContDiffOn ℝ ∞ (besseli ν) (Ioi 0) :=
  contDiffOn_infty.mpr fun n => contDiffOn_besseli_finite n hν

lemma iteratedDeriv_angularIntegral {ν : ℂ} (hν : -(1/2 : ℝ) < ν.re) (k : ℕ)
    {x : ℝ} (hx : 0 < x) : iteratedDeriv k (angularIntegral 0 ν) x = angularIntegral k ν x :=
  iteratedDeriv_sequence (fun k => angularIntegral k ν) (fun k x _ => hasDerivAt_angularIntegral k hν x) k hx

lemma iteratedDeriv_besseli_eq {ν : ℂ} (hν : -(1/2 : ℝ) < ν.re) (k : ℕ)
    {x : ℝ} (hx : 0 < x) :
    iteratedDeriv k (besseli ν) x = ∑ j ∈ range (k+1),
      (k.choose j : ℂ)*jPrefactor ν j x*angularIntegral (k-j) ν x := by
  have hn : ContDiffAt ℝ k (BesselJ.normalization ν) x := by
    rw [← jPrefactor_zero]
    exact (contDiffOn_sequence (jPrefactor ν) (fun k x hx => hasDerivAt_jPrefactor ν k hx) k 0).contDiffAt
      (Ioi_mem_nhds hx)
  have hp : ContDiffAt ℝ k (angularIntegral 0 ν) x :=
    (contDiffOn_sequence (fun k => angularIntegral k ν)
      (fun k x _ => hasDerivAt_angularIntegral k hν x) k 0).contDiffAt (Ioi_mem_nhds hx)
  have he : besseli ν = BesselJ.normalization ν * angularIntegral 0 ν := rfl
  rw [he,iteratedDeriv_mul hn hp]
  simp_rw [iteratedDeriv_normalization ν _ hx,iteratedDeriv_angularIntegral hν _ hx]

lemma norm_angularIntegral_le {ν : ℂ} (hν : 0 ≤ ν.re) (k : ℕ) (x : ℝ) :
    ‖angularIntegral k ν x‖ ≤ Real.exp |x| *Real.pi := by
  have hb := norm_integral_le_of_norm_le ((BesselJ.integrable_weight_norm (ν := 0) (by norm_num)).const_mul (Real.exp |x|))
    (show ∀ᵐ u : ℝ ∂volume.restrict (Set.Ioo (-1 : ℝ) 1),
      ‖angularJet k ν x u‖ ≤ Real.exp |x| *(1-u^2)^((0 : ℂ).re-1/2) from by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      apply (norm_angularJet_le k ν x hu).trans
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      rw [BesselJ.norm_weight _ hu]
      exact Real.rpow_le_rpow_of_exponent_ge (BesselJ.one_sub_sq_pos hu)
        (by nlinarith [sq_nonneg u]) (by simpa using hν))
  simpa only [angularIntegral,integral_const_mul,zero_re,zero_sub,BesselJ.integral_weight_half] using hb

lemma norm_iteratedDeriv_I_strip_le {r : ℝ} (hr : r ∈ Set.Icc 0 1) (τ : ℝ) (k : ℕ)
    {x : ℝ} (hx : 0 < x) :
    x^k*‖iteratedDeriv k (besseli ((r : ℂ)+I*(τ : ℂ))) x‖ ≤
      derivativeConstant k * (‖BesselJ.normalization ((r : ℂ)+I*(τ : ℂ)) x‖*(Real.exp |x| *Real.pi))*(1+|τ|+x)^k := by
  let ν : ℂ := (r : ℂ)+I*(τ : ℂ)
  have hν : -(1/2 : ℝ) < ν.re := by dsimp [ν]; simp; linarith [hr.1]
  have hp : 0 ≤ ν.re := by simpa [ν] using hr.1
  rw [iteratedDeriv_besseli_eq hν k hx]
  calc
    _ ≤ ∑ j ∈ range (k+1), x^k*‖(k.choose j : ℂ)*jPrefactor ν j x*angularIntegral (k-j) ν x‖ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (pow_nonneg hx.le k)
    _ ≤ ∑ j ∈ range (k+1), ((k.choose j : ℝ)*(j.factorial : ℝ)) *
        ((‖BesselJ.normalization ν x‖*(Real.exp |x| *Real.pi))*(1+|τ|+x)^k) := by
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
        _ ≤ x^k*((k.choose j : ℝ)*(((j.factorial : ℝ)*(1+|τ|)^j/x^j)*‖BesselJ.normalization ν x‖)*(Real.exp |x| *Real.pi)) := by
          gcongr
          · exact norm_falling_strip_le hr τ j
          · exact norm_angularIntegral_le hp (k-j) x
        _ = ((k.choose j : ℝ)*(j.factorial : ℝ))*(‖BesselJ.normalization ν x‖*(Real.exp |x| *Real.pi))*
            (x^(k-j)*(1+|τ|)^j) := by rw [← hpow]; ring
        _ ≤ ((k.choose j : ℝ)*(j.factorial : ℝ))*(‖BesselJ.normalization ν x‖*(Real.exp |x| *Real.pi))*(1+|τ|+x)^k :=
          mul_le_mul_of_nonneg_left hpowers (by positivity)
        _ = _ := by rw [abs_of_pos hx]; ring
    _ ≤ derivativeConstant k*((‖BesselJ.normalization ν x‖*(Real.exp |x| *Real.pi))*(1+|τ|+x)^k) := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (by unfold derivativeConstant; linarith) (by positivity)
    _ = _ := by ring

lemma continuous_angularIntegral_line {r : ℝ} (hr : 0 ≤ r) (k : ℕ) (x : ℝ) :
    Continuous (fun τ : ℝ => angularIntegral k ((r : ℂ)+I*(τ : ℂ)) x) := by
  apply continuous_of_dominated (bound := fun u : ℝ => Real.exp |x| *(1-u^2)^(-(1/2 : ℝ)))
  · intro τ
    exact (integrable_angularJet k (ν := (r : ℂ)+I*(τ : ℂ)) (by simp; linarith) x).aestronglyMeasurable
  · intro τ
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    apply (norm_angularJet_le k ((r : ℂ)+I*(τ : ℂ)) x hu).trans
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    rw [BesselJ.norm_weight _ hu]
    apply Real.rpow_le_rpow_of_exponent_ge (BesselJ.one_sub_sq_pos hu) (by nlinarith [sq_nonneg u])
    simp
    exact hr
  · simpa only [IntegrableOn,zero_re,zero_sub] using
      (BesselJ.integrable_weight_norm (ν := 0) (by norm_num)).const_mul (Real.exp |x|)
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    apply Continuous.const_mul
    exact (by fun_prop : Continuous (fun τ : ℝ => (r : ℂ)+I*(τ : ℂ)-1/2)).const_cpow
      (Or.inl (Complex.ofReal_ne_zero.mpr (BesselJ.one_sub_sq_pos hu).ne'))

lemma continuous_iteratedDeriv_I_line {r : ℝ} (hr : 0 ≤ r) (k : ℕ) {x : ℝ} (hx : 0 < x) :
    Continuous (fun τ : ℝ => iteratedDeriv k (besseli ((r : ℂ)+I*(τ : ℂ))) x) := by
  have he (τ : ℝ) := iteratedDeriv_besseli_eq (ν := (r : ℂ)+I*(τ : ℂ)) (by simp; linarith) k hx
  simp_rw [he]
  apply continuous_finsetSum
  intro j hj
  apply Continuous.mul _ (continuous_angularIntegral_line hr (k-j) x)
  apply Continuous.const_mul
  simp_rw [jPrefactor_eq _ _ hx]
  apply Continuous.mul _ ((continuous_normalization_order hx).comp (by fun_prop))
  apply Continuous.div_const
  unfold falling
  fun_prop

end DirichletWeylBound.BesselISmooth
