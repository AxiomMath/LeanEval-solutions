module
public import Mathlib.Analysis.RCLike.Sqrt

set_option maxSynthPendingDepth 3

@[expose] public section
namespace DirichletWeylBound.MaassStrictSpectralOrder

/-- Positive eigenvalues give the strict bound needed for central even Gamma factors. -/
theorem of_sq {ν : ℂ} {lam : ℝ} (hL : 0<lam) (hν : ν^2=1/4-(lam:ℂ)) : |ν.re|<1/2 := by
  have hr := congrArg Complex.re hν
  have hi := congrArg Complex.im hν
  simp only [pow_two,Complex.mul_re,Complex.mul_im,Complex.sub_re,Complex.sub_im,
    Complex.div_ofNat_re,Complex.div_ofNat_im,Complex.one_re,Complex.one_im,
    Complex.ofReal_re,Complex.ofReal_im] at hr hi
  by_cases hzero : ν.im=0
  · rw [hzero] at hr
    exact abs_lt.mpr ⟨by nlinarith,by nlinarith⟩
  · have hm : ν.re*ν.im=0 := by nlinarith
    rw [(mul_eq_zero.mp hm).resolve_right hzero,abs_zero]
    norm_num

/-- The actual canonical complex square-root order has strictly bounded real part. -/
theorem sqrt_bound {lam : ℝ} (hL : 0<lam) :
    |(Complex.sqrt (1/4-(lam:ℂ))).re|<1/2 :=
  of_sq hL (Complex.cpow_nat_inv_pow _ (by norm_num : (2:ℕ)≠0))

/-- The real exceptional order lies in the precise half-open interval. -/
theorem exceptional {lam : ℝ} (hL : 0<lam) (hL' : lam≤1/4) :
    0≤Real.sqrt (1/4-lam) ∧ Real.sqrt (1/4-lam)<1/2 := by
  refine ⟨Real.sqrt_nonneg _,?_⟩
  have h := Real.sq_sqrt (sub_nonneg.mpr hL')
  nlinarith [Real.sqrt_nonneg (1/4-lam)]

end DirichletWeylBound.MaassStrictSpectralOrder
