module

public import LeanEval.DirichletWeyl.WeylBoundDraft.ShortExponentialMultiplier
public import LeanEval.DirichletWeyl.WeylBoundDraft.CoshResidualPhase

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory
open scoped ContDiff
namespace DirichletWeylBound.ShortMellinSeparation
open ShortExponentialMultiplier CubicPhaseMellin

/-- Positive-sign unitary Mellin character. -/
def character (z y : ℝ) : ℂ := Complex.exp (((y*Real.log z:ℝ):ℂ)*I)

lemma norm_character (z y : ℝ) : ‖character z y‖=1 := by
  simp [character,Complex.norm_exp]

lemma measurable_character : Measurable (fun p : ℝ×ℝ => character p.1 p.2) := by
  unfold character
  fun_prop

lemma character_mul {x z : ℝ} (hx : 0<x) (hz : 0<z) (y : ℝ) :
    character (x*z) y = character x y*character z y := by
  unfold character
  rw [Real.log_mul hx.ne' hz.ne',← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Literal phase separation at every nonzero v. -/
lemma residual_inversion {η : ℝ → ℂ} {a b : ℝ} (hη : ContDiff ℝ ∞ η)
    (ha : 0<a) (hs : Function.support η ⊆ Icc a b) {x v : ℝ}
    (hx : 0<x) (hv : v≠0) (P : ℝ) :
    phaseProfile η P (x*CoshResidualPhase.shape v) =
      ∫ y : ℝ, character x y*character (CoshResidualPhase.shape v) y*kernel η P y := by
  rw [ShortExponentialMultiplier.inversion hη ha hs (mul_pos hx (CoshResidualPhase.shape_pos hv)) P]
  apply integral_congr_ae
  filter_upwards [] with y
  rw [← character_mul hx (CoshResidualPhase.shape_pos hv)]
  rfl

/-- The exact separated integral has an absolute product majorant before Fubini. -/
lemma integrable_joint {μ : Measure ℝ} [SFinite μ] {g η : ℝ → ℂ} {a b : ℝ}
    (hg : Integrable g μ) (hη : ContDiff ℝ ∞ η) (ha : 0<a)
    (hs : Function.support η ⊆ Icc a b) (P x : ℝ) :
    Integrable (fun p : ℝ×ℝ =>
      g p.1*kernel η P p.2*(character x p.2*character (CoshResidualPhase.shape p.1) p.2))
      (μ.prod volume) := by
  have hm : Measurable (fun p : ℝ×ℝ => character x p.2*character (CoshResidualPhase.shape p.1) p.2) := by
    apply Measurable.mul
    · exact measurable_character.comp (measurable_const.prodMk measurable_snd)
    · exact measurable_character.comp
        ((CoshResidualPhase.contDiff_shape.continuous.measurable.comp measurable_fst).prodMk measurable_snd)
  have h := (hg.mul_prod (integrable_kernel hη ha hs P)).bdd_mul hm.aestronglyMeasurable
    (Filter.Eventually.of_forall (fun p => (by
      rw [norm_mul,norm_character,norm_character]
      norm_num : ‖character x p.2*character (CoshResidualPhase.shape p.1) p.2‖≤(1:ℝ))))
  convert h using 1
  funext p
  ring

/-- Exact extra-direction Mellin separation, valid for every actual integrable amplitude. -/
theorem integral_eq {μ : Measure ℝ} [SFinite μ] {g η : ℝ → ℂ} {a b : ℝ}
    (hg : Integrable g μ) (hη : ContDiff ℝ ∞ η) (ha : 0<a)
    (hs : Function.support η ⊆ Icc a b) {x : ℝ} (hx : 0<x)
    (hv : ∀ᵐ v ∂μ, v≠0) (P : ℝ) :
    (∫ v : ℝ, phaseProfile η P (x*CoshResidualPhase.shape v)*g v ∂μ) =
      ∫ y : ℝ, character x y*kernel η P y*
        ∫ v : ℝ, character (CoshResidualPhase.shape v) y*g v ∂μ := by
  have hp : (fun v : ℝ => phaseProfile η P (x*CoshResidualPhase.shape v)*g v) =ᵐ[μ]
      fun v => ∫ y : ℝ, g v*kernel η P y*(character x y*character (CoshResidualPhase.shape v) y) := by
    filter_upwards [hv] with v hv
    rw [residual_inversion hη ha hs hx hv P,← integral_mul_const]
    apply integral_congr_ae
    filter_upwards [] with y
    ring
  rw [integral_congr_ae hp,integral_integral_swap (integrable_joint hg hη ha hs P x)]
  apply integral_congr_ae
  filter_upwards [] with y
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with v
  ring

end DirichletWeylBound.ShortMellinSeparation
