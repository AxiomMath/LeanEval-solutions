module
public import LeanEval.DirichletWeyl.WeylBoundDraft.LowTestHolomorphicRoot
public import LeanEval.DirichletWeyl.WeylBoundDraft.SpectralCauchy

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.LowTestSquareRootPacket
open Complex Set
open scoped ContDiff

/-- The actual holomorphic low-test square-root packet. -/
def packet (T : ℝ) (z : ℂ) : ℂ := Complex.exp (-z^2/(2*(T:ℂ)^2))*LowTestHolomorphicRoot.root z/T
lemma even (T : ℝ) (z : ℂ) : packet T (-z)=packet T z := by
  simp only [packet,neg_sq,LowTestHolomorphicRoot.even]
lemma holomorphic (T : ℝ) : DifferentiableOn ℂ (packet T) LowTestGammaProduct.strip := by
  exact ((by fun_prop : Differentiable ℂ (fun z : ℂ => Complex.exp (-z^2/(2*(T:ℂ)^2)))).differentiableOn.mul
    LowTestHolomorphicRoot.holomorphic).div_const _
lemma analyticAt (T : ℝ) {z : ℂ} (hz : z∈LowTestGammaProduct.strip) : AnalyticAt ℂ (packet T) z :=
  (holomorphic T).analyticAt (LowTestGammaProduct.isOpen_strip.mem_nhds hz)
lemma continuous_real (T : ℝ) : Continuous (fun t : ℝ => packet T (t:ℂ)) :=
  (holomorphic T).continuousOn.comp_continuous Complex.continuous_ofReal LowTestGammaProduct.real_mem
lemma smooth_real (T : ℝ) : ContDiff ℝ ∞ (fun t : ℝ => packet T (t:ℂ)) := by
  apply contDiff_of_differentiable_iteratedDeriv
  intro n hn t
  exact (SpectralCauchy.hasDerivAt_real_iteratedDeriv
    (fun t => analyticAt T (LowTestGammaProduct.real_mem t)) n t).differentiableAt

lemma gaussian_re (T : ℝ) (z : ℂ) : (-z^2/(2*(T:ℂ)^2)).re=(z.im^2-z.re^2)/(2*T^2) := by
  rw [show (2:ℂ)*(T:ℂ)^2=((2*T^2:ℝ):ℂ) by push_cast; rfl,Complex.div_ofReal_re]
  simp [pow_two,Complex.mul_re]
lemma norm_packet (T : ℝ) (z : ℂ) : ‖packet T z‖=
    Real.exp ((z.im^2-z.re^2)/(2*T^2))*‖LowTestHolomorphicRoot.root z‖/|T| := by
  rw [packet,norm_div,norm_mul,Complex.norm_exp,gaussian_re,Complex.norm_real,Real.norm_eq_abs]

/-- Uniform horizontal Gaussian control on every closed strip strictly inside the root domain. -/
theorem shifted_gaussian {σ : ℝ} (hσ : 0≤σ) (hσlt : σ<3/2) :
    ∃B : ℝ,0<B ∧ ∀T : ℝ,0<T→∀z : ℂ,|z.im|≤σ→
      ‖packet T z‖≤B/T*Real.exp ((σ^2-z.re^2)/(2*T^2)) := by
  obtain ⟨B,hB,hbound⟩ := LowTestHolomorphicRoot.bounded_on_substrip hσ hσlt
  refine ⟨B,hB,?_⟩
  intro T hT z hz
  rw [norm_packet,abs_of_pos hT]
  have hsq : z.im^2≤σ^2 := by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg z.im) hz 2
  have he : Real.exp ((z.im^2-z.re^2)/(2*T^2))≤Real.exp ((σ^2-z.re^2)/(2*T^2)) :=
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (sub_le_sub_right hsq _) (by positivity))
  calc
    _ ≤ (Real.exp ((σ^2-z.re^2)/(2*T^2))*B)/T :=
      div_le_div_of_nonneg_right (mul_le_mul he (hbound z hz) (norm_nonneg _) (Real.exp_pos _).le) hT.le
    _ = _ := by ring

lemma norm_real_sq (T t : ℝ) : ‖packet T (t:ℂ)‖^2=
    Real.exp (-(t/T)^2)*((t^2+1/4)/Real.cosh (Real.pi*t))/T^2 := by
  rw [norm_packet,div_pow,mul_pow,LowTestHolomorphicRoot.norm_real_sq,sq_abs]
  simp only [ofReal_im,ofReal_re,zero_pow (by norm_num : (2:ℕ)≠0),zero_sub]
  congr 2
  rw [←Real.exp_nat_mul]
  congr 1
  push_cast
  ring

end DirichletWeylBound.LowTestSquareRootPacket
