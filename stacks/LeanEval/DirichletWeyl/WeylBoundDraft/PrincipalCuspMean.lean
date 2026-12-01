module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CuspScalingTransition
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaKernelCoefficient
public import LeanEval.DirichletWeyl.WeylBoundDraft.QuasiPeriodicZeroMean

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.PrincipalCuspMean
open UpperHalfPlane Complex Matrix Matrix.SpecialLinearGroup MeasureTheory
open CuspWidthArithmetic CuspScaling TernaryThetaKernelCoefficient
open scoped MatrixGroups

lemma width_dvd (N : ℕ) (σ : SL(2,ℤ)) : width N σ ∣ N := by
  rw [width_formula]
  exact Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)

lemma scaled_horizontal (N : ℕ) [NeZero N] (σ : SL(2,ℤ)) (y : ℝ) (hy : 0<y) (x : ℝ) :
    scaling N σ • horizontal (y/(width N σ:ℝ))
      (div_pos hy (by exact_mod_cast width_pos N σ)) (x/(width N σ:ℝ)) =
      σ • horizontal y hy x := by
  have hW : (width N σ:ℝ)≠0 := by exact_mod_cast (width_pos N σ).ne'
  rw [scaling,mul_smul]
  congr 1
  apply UpperHalfPlane.ext
  rw [CuspScalingTransition.dilation_coe]
  apply Complex.ext <;> simp [horizontal,Complex.mul_re,Complex.mul_im] <;> field_simp

lemma slice_eq (N : ℕ) [NeZero N] (F : ℍ → ℂ) (σ : SL(2,ℤ)) (y : ℝ) (hy : 0<y) :
    CuspTailEnergy.slice (q:=N) F σ y = (fun x => F (scaling N σ • horizontal y hy x)) := by
  funext x
  rw [CuspTailEnergy.slice,UpperHalfPlane.ofComplex_apply_of_im_pos (z:=(⟨x,y⟩:ℂ)) hy]
  rfl

/-- Original width-normalized unit mean and period imply a zero mean over the
exact principal period N in ordinary integral-cusp coordinates. -/
lemma integral_zero (N : ℕ) [NeZero N] (σ : SL(2,ℤ)) (F : ℍ → ℂ) (hF : Continuous F)
    (hp : ∀ (y : ℝ) (hy : 0<y), Function.Periodic (fun x => F (scaling N σ • horizontal y hy x)) 1)
    (hz : ∀ (y : ℝ) (hy : 0<y), (∫x in Set.Ico (0:ℝ) 1, F (scaling N σ • horizontal y hy x))=0)
    (y : ℝ) (hy : 0<y) :
    (∫x in Set.Ico (0:ℝ) (N:ℝ), F (σ • horizontal y hy x))=0 := by
  let W : ℝ := width N σ
  have hW : 0<W := by
    change 0<(width N σ:ℝ)
    exact_mod_cast width_pos N σ
  let g : ℝ → ℂ := fun x => F (scaling N σ • horizontal (y/W) (div_pos hy hW) x)
  have hg : Continuous g := hF.comp ((continuous_const_smul _).comp (continuous_horizontal _ _))
  have hg0 : (∫x in (0:ℝ)..1, g x)=0 := by
    rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1),←integral_Ico_eq_integral_Ioc]
    exact hz _ _
  obtain ⟨m,hm⟩ := width_dvd N σ
  have hr : (N:ℝ)/W=(m:ℝ) := by
    have hh : (N:ℝ)=W*(m:ℝ) := by
      change (N:ℝ)=(width N σ:ℝ)*(m:ℝ)
      exact_mod_cast hm
    rw [hh,mul_div_cancel_left₀ _ hW.ne']
  have hgm : (∫x in (0:ℝ)..(m:ℝ), g x)=0 := by
    simpa only [zero_add,mul_one] using
      QuasiPeriodicZeroMean.integral_nat_mul_zero (hp _ _) (fun a b => hg.intervalIntegrable a b) hg0 m 0
  have he (x : ℝ) : F (σ • horizontal y hy x)=g (x/W) := by
    dsimp only [g,W]
    rw [scaled_horizontal N σ y hy x]
  simp_rw [he]
  rw [integral_Ico_eq_integral_Ioc,←intervalIntegral.integral_of_le (by positivity : (0:ℝ)≤(N:ℝ)),
    intervalIntegral.integral_comp_div g hW.ne',zero_div,hr,hgm,smul_zero]

end DirichletWeylBound.PrincipalCuspMean
