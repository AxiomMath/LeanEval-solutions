module
public import LeanEval.DirichletWeyl.WeylBoundDraft.PositiveSeedApproximation
import Mathlib.MeasureTheory.Integral.DominatedConvergence

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.MixedSeedDiagonal
open MeasureTheory Set Filter
open scoped Topology ComplexConjugate

/-- The genuine mixed vertical hyperbolic pairing, linear in its first seed. -/
@[expose] def kernel (φ ψ:ℝ→ℂ) (y:ℝ) : ℂ := φ y*conj (ψ y)/(y:ℂ)^2

lemma norm_bound (φ ψ:ℝ→ℂ) (y:ℝ) :
    ‖kernel φ ψ y‖≤‖φ y‖^2/y^2+‖ψ y‖^2/y^2 := by
  simp only [kernel,norm_div,norm_mul,Complex.norm_conj,norm_pow,
    Complex.norm_real,Real.norm_eq_abs,sq_abs]
  rw [←add_div]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  nlinarith [sq_nonneg (‖φ y‖-‖ψ y‖),sq_nonneg ‖φ y‖,sq_nonneg ‖ψ y‖]

/-- Two genuine finite vertical energies imply absolute convergence of the mixed diagonal. -/
theorem integrable {φ ψ:ℝ→ℂ} (hφ:ContinuousOn φ (Ioi 0)) (hψ:ContinuousOn ψ (Ioi 0))
    (heφ:IntegrableOn (fun y:ℝ => ‖φ y‖^2/y^2) (Ioi 0))
    (heψ:IntegrableOn (fun y:ℝ => ‖ψ y‖^2/y^2) (Ioi 0)) :
    IntegrableOn (kernel φ ψ) (Ioi 0) := by
  have hc : ContinuousOn (kernel φ ψ) (Ioi 0) := by
    unfold kernel
    apply (hφ.mul (Complex.continuous_conj.comp_continuousOn hψ)).div
      (by fun_prop)
    intro y hy
    exact pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (ne_of_gt hy))
  exact (heφ.add heψ).mono' (hc.aestronglyMeasurable measurableSet_Ioi)
    (Eventually.of_forall (norm_bound φ ψ))

lemma factor (k l:ℕ) (φ ψ:ℝ→ℂ) (y:ℝ) :
    kernel (PositiveSeedApproximation.approximation k φ)
      (PositiveSeedApproximation.approximation l ψ) y=
      ((PositiveHeightCutoff.cutoff k y*PositiveHeightCutoff.cutoff l y:ℝ):ℂ)*kernel φ ψ y := by
  simp only [kernel,PositiveSeedApproximation.eq_mul,map_mul,Complex.conj_ofReal,Complex.ofReal_mul]
  ring

lemma norm_approximation_le (k l:ℕ) (φ ψ:ℝ→ℂ) (y:ℝ) :
    ‖kernel (PositiveSeedApproximation.approximation k φ)
      (PositiveSeedApproximation.approximation l ψ) y‖≤‖kernel φ ψ y‖ := by
  rw [factor,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (PositiveHeightCutoff.cutoff_nonneg _ _) (PositiveHeightCutoff.cutoff_nonneg _ _))]
  apply mul_le_of_le_one_left (norm_nonneg _)
  exact (mul_le_of_le_one_left (PositiveHeightCutoff.cutoff_nonneg l y)
    (PositiveHeightCutoff.cutoff_le_one k y)).trans (PositiveHeightCutoff.cutoff_le_one l y)

/-- The original two spatial cutoffs converge independently under the actual mixed integral. -/
theorem tendsto_integral {φ ψ:ℝ→ℂ} (hi:IntegrableOn (kernel φ ψ) (Ioi 0)) :
    Tendsto (fun p:ℕ×ℕ => ∫y:ℝ in Ioi 0,kernel
      (PositiveSeedApproximation.approximation p.1 φ)
      (PositiveSeedApproximation.approximation p.2 ψ) y) atTop
      (𝓝 (∫y:ℝ in Ioi 0,kernel φ ψ y)) := by
  have hm (p:ℕ×ℕ) : AEStronglyMeasurable (fun y => kernel
      (PositiveSeedApproximation.approximation p.1 φ)
      (PositiveSeedApproximation.approximation p.2 ψ) y) (volume.restrict (Ioi 0)) := by
    simp only [factor]
    exact ((Complex.continuous_ofReal.comp ((PositiveHeightCutoff.continuous_cutoff p.1).mul
      (PositiveHeightCutoff.continuous_cutoff p.2))).aestronglyMeasurable).mul hi.aestronglyMeasurable
  have hfst : Tendsto (Prod.fst:ℕ×ℕ→ℕ) atTop atTop := by
    rw [←prod_atTop_atTop_eq]; exact tendsto_fst
  have hsnd : Tendsto (Prod.snd:ℕ×ℕ→ℕ) atTop atTop := by
    rw [←prod_atTop_atTop_eq]; exact tendsto_snd
  apply tendsto_integral_filter_of_dominated_convergence (fun y => ‖kernel φ ψ y‖)
    (Eventually.of_forall hm)
    (Eventually.of_forall fun p => Eventually.of_forall (norm_approximation_le p.1 p.2 φ ψ)) hi.norm
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  apply tendsto_const_nhds.congr'
  filter_upwards [hfst.eventually (PositiveSeedApproximation.eventually_eq φ hy),
    hsnd.eventually (PositiveSeedApproximation.eventually_eq ψ hy)] with p hφ hψ
  simp only [kernel,hφ,hψ]

end DirichletWeylBound.MixedSeedDiagonal
