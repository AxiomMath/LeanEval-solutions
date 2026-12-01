module

public import LeanEval.DirichletWeyl.WeylBoundDraft.QuadraticConstantPairing
public import LeanEval.DirichletWeyl.WeylBoundDraft.LogarithmicInverseTests

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.QuadraticLogMoment
open Complex MeasureTheory Set QuadraticConstantPairing LogarithmicInverseTests

/-- The ordinary logarithmic compact test in the original incomplete Eisenstein convention. -/
def profile (g : ℝ → ℂ) (y : ℝ) : ℂ := (y:ℂ)*unlift g y

lemma profile_pos (g : ℝ → ℂ) {y : ℝ} (hy : 0<y) :
    profile g y=(Real.sqrt y:ℂ)*g (Real.log y) := by
  unfold profile
  rw [unlift_pos g hy]
  unfold LogarithmicL2Functions.lower
  have hw : y*y^(-1/2:ℝ)=Real.sqrt y := by
    calc
      _ = y^(1:ℝ)*y^(-1/2:ℝ) := by rw [Real.rpow_one]
      _ = y^(1/2:ℝ) := by rw [←Real.rpow_add hy]; norm_num
      _ = Real.sqrt y := (Real.sqrt_eq_rpow y).symm
  rw [←mul_assoc,←Complex.ofReal_mul,hw]

lemma continuous_profile (g : ℝ → ℂ) (hg : Continuous g) {a b : ℝ}
    (hs : Function.support g ⊆ Icc a b) : Continuous (profile g) :=
  Complex.continuous_ofReal.mul (continuous_unlift hg hs)

lemma support_profile (g : ℝ → ℂ) {a b : ℝ} (hs : Function.support g ⊆ Icc a b) :
    Function.support (profile g) ⊆ Icc (Real.exp a) (Real.exp b) := by
  intro y hy
  apply support_unlift hs
  intro hu
  exact hy (by simp [profile,hu])

/-- Actual exponential substitution of the constant moment, with the correct decaying weight. -/
theorem moment_profile (g : ℝ → ℂ) :
    moment (profile g)=∫ x : ℝ, (Real.exp (-x/2):ℂ)*g x := by
  unfold moment
  rw [←MeasureTheory.integral_comp_exp]
  apply integral_congr_ae
  exact ae_of_all _ (fun x => by
    dsimp only
    rw [Complex.real_smul]
    unfold profile
    rw [unlift_pos g (Real.exp_pos x)]
    unfold LogarithmicL2Functions.lower
    rw [Real.log_exp,←Real.exp_mul]
    have he : x*(-1/2:ℝ)=-x/2 := by ring
    rw [he]
    field_simp [Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero x)])

lemma integrable_log_moment (g : ℝ → ℂ) (hg : Continuous g) {a b : ℝ}
    (hs : Function.support g ⊆ Icc a b) :
    Integrable (fun x : ℝ => (Real.exp (-x/2):ℂ)*g x) := by
  apply Continuous.integrable_of_hasCompactSupport
  · fun_prop
  · exact (HasCompactSupport.intro isCompact_Icc (fun x hx =>
      Function.notMem_support.mp (fun h => hx (hs h)))).mul_left

end DirichletWeylBound.QuadraticLogMoment
