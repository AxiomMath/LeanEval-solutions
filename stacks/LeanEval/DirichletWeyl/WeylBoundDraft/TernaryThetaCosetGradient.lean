module

public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaCosetZDifferential
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaCuspJets

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.TernaryThetaCosetGradient
open UpperHalfPlane Set Filter Complex
open TernaryThetaCosetKernel TernaryThetaDiscriminant TernaryThetaCosetZDifferential
open TernaryThetaSummandDifferential TernaryThetaMajorantDifferential
open TernaryThetaCosetTauRegularity TernaryThetaPartialDerivatives
open scoped ContDiff

lemma majorant_first_bound (z : ℍ) (w : Fin 3 → ℝ) :
    z.im * |Rx z.re z.im w| ≤ 2*TernaryThetaMajorant.majorant z w ∧
      z.im * |Ry z.re z.im w| ≤ 2*TernaryThetaMajorant.majorant z w := by
  have h := gradient_R z.re z.im w z.im_pos.ne'
  rw [R_eq_majorant] at h
  have hn := TernaryThetaMajorant.nonneg z w
  have hs : 0 ≤ (TernaryTraceZero.quadratic w)^2 := sq_nonneg _
  have hx : 0 ≤ (Rx z.re z.im w)^2 := sq_nonneg _
  have hy : 0 ≤ (Ry z.re z.im w)^2 := sq_nonneg _
  have hyx : 0 ≤ z.im^2 * (Rx z.re z.im w)^2 := mul_nonneg (sq_nonneg _) hx
  have hyy : 0 ≤ z.im^2 * (Ry z.re z.im w)^2 := mul_nonneg (sq_nonneg _) hy
  constructor
  · nlinarith [sq_abs (Rx z.re z.im w),sq_nonneg (z.im*|Rx z.re z.im w|-2*TernaryThetaMajorant.majorant z w)]
  · nlinarith [sq_abs (Ry z.re z.im w),sq_nonneg (z.im*|Ry z.re z.im w|-2*TernaryThetaMajorant.majorant z w)]

lemma first_x (N : ℕ) [NeZero N] (r : Residues N) (τ : ℍ) (x y : ℝ) (hy : 0 < y) :
    deriv (fun t => ordinary N r τ (t,y)) x =
      ∑' w, dx (2*Real.pi) x y τ.re τ.im (point N r w) := by
  have hc : DifferentiableAt ℝ (fun t : ℝ => (t,Real.log y)) x :=
    (differentiableAt_id.prodMk (differentiableAt_const _))
  simp_rw [ordinary_eq_tsum]
  rw [CompactSmoothSeriesCurve.deriv_comp (logTerm_smooth N r τ) (logTerm_bounds N r τ) hc]
  apply tsum_congr
  intro w
  have he : logTerm N r τ w ∘ (fun t : ℝ => (t,Real.log y)) =
      (fun t => kernel (2*Real.pi) t y τ.re τ.im (point N r w)) :=
    funext (fun t => logTerm_eq_kernel N r τ w t y hy)
  rw [he]
  exact (derivative_x _ _ _ _ _ _).deriv

lemma first_y (N : ℕ) [NeZero N] (r : Residues N) (τ : ℍ) (x y : ℝ) (hy : 0 < y) :
    deriv (fun t => ordinary N r τ (x,t)) y =
      ∑' w, dy (2*Real.pi) x y τ.re τ.im (point N r w) := by
  have hc : DifferentiableAt ℝ (fun t : ℝ => (x,Real.log t)) y :=
    (differentiableAt_const _).prodMk (Real.differentiableAt_log hy.ne')
  simp_rw [ordinary_eq_tsum]
  rw [CompactSmoothSeriesCurve.deriv_comp (logTerm_smooth N r τ) (logTerm_bounds N r τ) hc]
  apply tsum_congr
  intro w
  have he : logTerm N r τ w ∘ (fun t : ℝ => (x,Real.log t)) =ᶠ[nhds y]
      (fun t => kernel (2*Real.pi) x t τ.re τ.im (point N r w)) := by
    filter_upwards [isOpen_Ioi.mem_nhds hy] with t ht
    exact logTerm_eq_kernel N r τ w x t ht
  exact he.deriv_eq.trans (derivative_y _ _ _ _ _ _ hy.ne').deriv

lemma scaled_summand_bounds (N : ℕ) (r : Residues N) (z τ : ℍ) (w : Fin 3 → ℤ) :
    z.im * ‖dx (2*Real.pi) z.re z.im τ.re τ.im (point N r w)‖ ≤
      (2*τ.im*Real.sqrt τ.im) * ‖jet N r z w 0 1 (τ.re,τ.im)‖ ∧
    z.im * ‖dy (2*Real.pi) z.re z.im τ.re τ.im (point N r w)‖ ≤
      (2*τ.im*Real.sqrt τ.im) * ‖jet N r z w 0 1 (τ.re,τ.im)‖ := by
  have h := majorant_first_bound z (point N r w)
  have hs : 0 ≤ Real.sqrt τ.im := Real.sqrt_nonneg _
  have hv : 0 ≤ τ.im := τ.im_pos.le
  have hm : ‖jet N r z w 0 1 (τ.re,τ.im)‖ =
      (2*Real.pi)*TernaryThetaMajorant.majorant z (point N r w) *
        ‖scalarTerm z τ.re τ.im (point N r w)‖ := by
    simp only [jet,pow_one,pow_zero,mul_one,norm_mul,norm_vFactor]
  rw [hm]
  simp only [dx,dy,norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos τ.im_pos,kernel_eq_scalarTerm,norm_mul,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hs,abs_of_pos Real.pi_pos,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  constructor
  · calc
      _ = (2*Real.pi*τ.im*Real.sqrt τ.im*‖scalarTerm z τ.re τ.im (point N r w)‖) *
        (z.im*|Rx z.re z.im (point N r w)|) := by ring
      _ ≤ _ := by
        have hh := mul_le_mul_of_nonneg_left h.1
          (by positivity : 0 ≤ 2*Real.pi*τ.im*Real.sqrt τ.im*‖scalarTerm z τ.re τ.im (point N r w)‖)
        nlinarith only [hh]
  · calc
      _ = (2*Real.pi*τ.im*Real.sqrt τ.im*‖scalarTerm z τ.re τ.im (point N r w)‖) *
        (z.im*|Ry z.re z.im (point N r w)|) := by ring
      _ ≤ _ := by
        have hh := mul_le_mul_of_nonneg_left h.2
          (by positivity : 0 ≤ 2*Real.pi*τ.im*Real.sqrt τ.im*‖scalarTerm z τ.re τ.im (point N r w)‖)
        nlinarith only [hh]

lemma scaled_tsum_bound {ι : Type*} (f : ι → ℂ) (b : ι → ℝ)
    (hb : Summable b) (a : ℝ) (ha : 0 ≤ a) (h : ∀ i, a*‖f i‖ ≤ b i) :
    a*‖∑' i, f i‖ ≤ ∑' i,b i := by
  have he (i : ι) : ‖(a : ℂ)*f i‖ = a*‖f i‖ := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ha]
  have hs : Summable (fun i => (a : ℂ)*f i) := hb.of_norm_bounded (fun i => by rw [he];exact h i)
  calc
    _ = ‖∑' i, (a : ℂ)*f i‖ := by
      rw [tsum_mul_left,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ha]
    _ ≤ ∑' i, ‖(a : ℂ)*f i‖ := norm_tsum_le_tsum_norm hs.norm
    _ ≤ _ := hs.norm.tsum_le_tsum (fun i => by rw [he]; exact h i) hb

/-- Both actual first coordinate derivatives have a polynomial hyperbolic cusp bound,
uniform on every positive bounded tau-height band. -/
lemma cusp_first_bound (N : ℕ) [NeZero N] (r : Residues N) (σ : Matrix.SpecialLinearGroup (Fin 2) ℤ)
    {δ : ℝ} (hδ : 0 < δ) (M : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℍ, |z.re| ≤ 1/2 → 1 ≤ z.im →
      ∀ τ : ℍ, δ ≤ τ.im → τ.im ≤ M →
        (σ • z).im * ‖deriv (fun t => ordinary N r τ (t,(σ • z).im)) (σ • z).re‖ ≤ C*z.im^6 ∧
        (σ • z).im * ‖deriv (fun t => ordinary N r τ ((σ • z).re,t)) (σ • z).im‖ ≤ C*z.im^6 := by
  obtain ⟨C,hC,h⟩ := TernaryThetaCuspJets.jet_bound N r σ hδ 0 1
  let A := 2*max M 0*Real.sqrt (max M 0)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  refine ⟨A*C*(∑' w,TernaryThetaGaussianScale.tripleWeight w),by
    exact mul_nonneg (mul_nonneg hA hC) (tsum_nonneg TernaryThetaGaussianScale.tripleWeight_nonneg),?_⟩
  intro z hx hy τ hδτ hM
  have hτ : 2*τ.im*Real.sqrt τ.im ≤ A := by
    dsimp [A]
    gcongr <;> exact hM.trans (le_max_left _ _)
  have hb (w : Fin 3 → ℤ) := h z hx hy (τ.re,τ.im) hδτ w
  have hscaled (w : Fin 3 → ℤ) := scaled_summand_bounds N r (σ • z) τ w
  have hbound (w : Fin 3 → ℤ) :
      (2*τ.im*Real.sqrt τ.im)*‖jet N r (σ • z) w 0 1 (τ.re,τ.im)‖ ≤
        A*C*z.im^6*TernaryThetaGaussianScale.tripleWeight w := by
    calc
      _ ≤ A*(C*z.im^6*TernaryThetaGaussianScale.tripleWeight w) :=
        mul_le_mul hτ (hb w) (norm_nonneg _) hA
      _ = _ := by ring
  have hs := TernaryThetaGaussianScale.summable_tripleWeight.mul_left (A*C*z.im^6)
  rw [first_x N r τ _ _ (σ • z).im_pos,first_y N r τ _ _ (σ • z).im_pos]
  constructor
  · have ht := scaled_tsum_bound (fun w => dx (2*Real.pi) (σ • z).re (σ • z).im τ.re τ.im (point N r w))
      _ hs (σ • z).im (σ • z).im_pos.le (fun w => (hscaled w).1.trans (hbound w))
    convert ht using 1
    rw [tsum_mul_left]
    ring
  · have ht := scaled_tsum_bound (fun w => dy (2*Real.pi) (σ • z).re (σ • z).im τ.re τ.im (point N r w))
      _ hs (σ • z).im (σ • z).im_pos.le (fun w => (hscaled w).2.trans (hbound w))
    convert ht using 1
    rw [tsum_mul_left]
    ring

end DirichletWeylBound.TernaryThetaCosetGradient
