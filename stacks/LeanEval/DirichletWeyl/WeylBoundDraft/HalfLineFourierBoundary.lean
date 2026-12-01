module
public import LeanEval.DirichletWeyl.WeylBoundDraft.HalfLineL2Damping
public import Mathlib.Analysis.Fourier.LpSpace
import LeanEval.DirichletWeyl.WeylBoundDraft.L2MassControl

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.HalfLineFourierBoundary
open Complex MeasureTheory Filter HalfLineL2Damping
open scoped Topology FourierTransform

/-- Contractive damping tends strongly to the identity along every countably generated filter. -/
theorem tendsto_operator {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    (R : ℝ) (σ : ι → ℝ) (hσ : ∀ i, 0 ≤ σ i) (hlim : Tendsto σ l (𝓝 0)) (F : H) :
    Tendsto (fun i => operator R (σ i) (hσ i) F) l (𝓝 F) := by
  let f : ι → ℝ → ℂ := fun i x => weight R (σ i) x * F x
  have hi : Integrable (fun x : ℝ => (2*‖F x‖)^2) volume := by
    have h := (Lp.memLp F).norm.const_mul (2:ℝ)
    exact h.integrable_sq
  have hbound : ∀ i, ∀ᵐ x ∂volume, ‖‖f i x-F x‖^2‖ ≤ (2*‖F x‖)^2 := by
    intro i
    exact ae_of_all volume (fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      apply pow_le_pow_left₀ (norm_nonneg _)
      apply (norm_sub_le _ _).trans
      have hb : ‖f i x‖ ≤ ‖F x‖ := by
        dsimp [f]
        rw [norm_mul]
        exact (mul_le_mul_of_nonneg_right (norm_weight_le R (σ i) (hσ i) x)
          (norm_nonneg _)).trans_eq (one_mul _)
      linarith)
  have hpoint : ∀ x, Tendsto (fun i => f i x) l (𝓝 (F x)) := by
    intro x
    have h := Complex.continuous_ofReal.continuousAt.tendsto.comp
      (Real.continuous_exp.continuousAt.tendsto.comp (hlim.mul_const (min x R-R)))
    simpa only [f,weight,Function.comp_apply,zero_mul,Real.exp_zero,Complex.ofReal_one,one_mul] using
      h.mul_const (F x)
  have hd : Tendsto (fun i => ∫ x : ℝ, ‖f i x-F x‖^2) l (𝓝 (0:ℝ)) := by
    simpa only [integral_zero] using tendsto_integral_filter_of_dominated_convergence
      (F := fun i x => ‖f i x-F x‖^2) (f := fun _ : ℝ => (0:ℝ))
      (fun x : ℝ => (2*‖F x‖)^2)
      (Eventually.of_forall fun i =>
        (((continuous_weight R (σ i)).aestronglyMeasurable.mul (Lp.aestronglyMeasurable F)).sub
          (Lp.aestronglyMeasurable F)).norm.pow 2)
      (Eventually.of_forall hbound) hi
      (ae_of_all volume fun x => by
        simpa only [sub_self,norm_zero,zero_pow (by decide : (2:ℕ)≠0)] using
          ((hpoint x).sub (tendsto_const_nhds (x := F x))).norm.pow 2)
  have he (i : ι) : ‖operator R (σ i) (hσ i) F-F‖^2 = ∫ x : ℝ, ‖f i x-F x‖^2 := by
    rw [← L2MassControl.integral_sq_norm]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (operator R (σ i) (hσ i) F) F,
      operator_ae R (σ i) (hσ i) F] with x hx hw
    simp only [hx,Pi.sub_apply,hw,f]
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simp_rw [← he] at hd
  simpa only [Real.sqrt_sq_eq_abs,abs_norm,Real.sqrt_zero] using hd.sqrt

/-- Genuine L² Fourier transforms have the corresponding strong boundary value. -/
theorem tendsto_fourier {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    (R : ℝ) (σ : ι → ℝ) (hσ : ∀ i, 0 ≤ σ i) (hlim : Tendsto σ l (𝓝 0)) (F : H) :
    Tendsto (fun i => 𝓕 (operator R (σ i) (hσ i) F)) l (𝓝 (𝓕 F)) :=
  (Lp.fourierTransformₗᵢ ℝ ℂ).continuous.continuousAt.tendsto.comp
    (tendsto_operator R σ hσ hlim F)

end DirichletWeylBound.HalfLineFourierBoundary
