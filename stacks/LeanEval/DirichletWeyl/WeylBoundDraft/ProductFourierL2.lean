module
public import LeanEval.DirichletWeyl.WeylBoundDraft.IntervalFourierL2
import all LeanEval.DirichletWeyl.WeylBoundDraft.ProductMeanL2

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.ProductFourierL2
open MeasureTheory UnitIntervalFourier IntervalFourierL2 CuspFourierPhase Filter
open scoped ENNReal Topology
variable {β : Type*} [MeasurableSpace β] (ν : Measure β) [IsFiniteMeasure ν]

local instance : IsProbabilityMeasure (volume.restrict (Set.Ico (0:ℝ) 1)) := ⟨by simp⟩

/-- Actual horizontal Fourier polynomial at each height. -/
@[expose] def poly (F : ℝ × β → ℂ) (s : Finset ℤ) (p : ℝ × β) : ℂ :=
  IntervalFourierL2.poly (fun x => F (x,p.2)) s p.1

/-- The literal coefficients are measurable in the second coordinate. -/
theorem measurable_coeff {F : ℝ × β → ℂ} (hF : Measurable F) (n : ℤ) :
    Measurable (fun y => coeff (fun x => F (x,y)) n) := by
  exact ((((smooth (-n)).continuous.measurable.comp measurable_fst).mul hF).stronglyMeasurable.integral_prod_left').measurable

/-- Every finite Fourier polynomial is a genuine measurable product function. -/
theorem measurable_poly {F : ℝ × β → ℂ} (hF : Measurable F) (s : Finset ℤ) :
    Measurable (poly F s) := by
  unfold poly IntervalFourierL2.poly
  exact Finset.measurable_sum s (fun n hn =>
    ((measurable_coeff hF n).comp measurable_snd).mul
      ((smooth n).continuous.measurable.comp measurable_fst))

/-- Genuine product L² gives scalar L² fibers almost everywhere. -/
theorem fibers {F : ℝ × β → ℂ} (hF : Measurable F)
    (hf : MemLp F 2 ((volume.restrict (Set.Ico (0:ℝ) 1)).prod ν)) :
    ∀ᵐ y ∂ν, MemLp (fun x => F (x,y)) 2 (volume.restrict (Set.Ico (0:ℝ) 1)) := by
  have hi : Integrable (fun p => ‖F p‖^2) ((volume.restrict (Set.Ico (0:ℝ) 1)).prod ν) := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
  filter_upwards [hi.prod_left_ae] with y hy
  exact (memLp_two_iff_integrable_sq_norm
    (hF.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable).mpr hy

/-- Actual Fourier coefficient functions themselves are L² in height. -/
theorem coeff_memLp {F : ℝ × β → ℂ} (hF : Measurable F)
    (hf : MemLp F 2 ((volume.restrict (Set.Ico (0:ℝ) 1)).prod ν)) (n : ℤ) :
    MemLp (fun y => coeff (fun x => F (x,y)) n) 2 ν := by
  let G (p : ℝ × β) := phase (-n) p.1 * F p
  have hm : Measurable G := ((smooth (-n)).continuous.measurable.comp measurable_fst).mul hF
  have hg : MemLp G 2 ((volume.restrict (Set.Ico (0:ℝ) 1)).prod ν) :=
    hf.congr_norm hm.aestronglyMeasurable (Eventually.of_forall (fun p => by
      simp only [G,norm_mul,norm_phase,one_mul]))
  exact (memLp_congr_ae (ProductMeanL2.mean_congr _ _ hg.coeFn_toLp)).mp
    (ProductMeanL2.memLp_mean _ ν (hg.toLp G))

/-- Every finite product Fourier polynomial is genuinely L². -/
theorem poly_memLp {F : ℝ × β → ℂ} (hF : Measurable F)
    (hf : MemLp F 2 ((volume.restrict (Set.Ico (0:ℝ) 1)).prod ν)) (s : Finset ℤ) :
    MemLp (poly F s) 2 ((volume.restrict (Set.Ico (0:ℝ) 1)).prod ν) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have he : poly F ∅ = fun _ => (0:ℂ) := by
      funext p
      simp only [poly,IntervalFourierL2.poly,Finset.sum_empty]
    rw [he]
    exact (memLp_const (p := (2:ℝ≥0∞)) (μ := (volume.restrict (Set.Ico (0:ℝ) 1)).prod ν) (0:ℂ))
  | @insert n s hn ih =>
    have hc := (coeff_memLp ν hF hf n).comp_snd (volume.restrict (Set.Ico (0:ℝ) 1))
    have ht : MemLp (fun p : ℝ × β => coeff (fun x => F (x,p.2)) n * phase n p.1)
        2 ((volume.restrict (Set.Ico (0:ℝ) 1)).prod ν) :=
      hc.congr_norm (((measurable_coeff hF n).comp measurable_snd).mul
        ((smooth n).continuous.measurable.comp measurable_fst)).aestronglyMeasurable
        (Eventually.of_forall (fun p => by simp only [norm_mul,norm_phase,mul_one]))
    have he : poly F (insert n s) = (fun p => coeff (fun x => F (x,p.2)) n * phase n p.1) + poly F s := by
      funext p
      simp only [poly,IntervalFourierL2.poly,Finset.sum_insert hn,Pi.add_apply]
    rw [he]
    exact ht.add ih

/-- Genuine product squared-error integrability, prior to any Fubini interchange. -/
theorem integrable_error {F : ℝ × β → ℂ} (hF : Measurable F)
    (hf : MemLp F 2 ((volume.restrict (Set.Ico (0:ℝ) 1)).prod ν)) (s : Finset ℤ) :
    Integrable (fun p => ‖F p-poly F s p‖^2) ((volume.restrict (Set.Ico (0:ℝ) 1)).prod ν) :=
  (memLp_two_iff_integrable_sq_norm (hf.sub (poly_memLp ν hF hf s)).aestronglyMeasurable).mp
    (hf.sub (poly_memLp ν hF hf s))

/-- Actual symmetric Fourier polynomials converge in full product squared L² mass. -/
theorem tendsto_error {F : ℝ × β → ℂ} (hF : Measurable F)
    (hf : MemLp F 2 ((volume.restrict (Set.Ico (0:ℝ) 1)).prod ν)) :
    Tendsto (fun N : ℕ => ∫ p, ‖F p-poly F (Finset.Icc (-(N:ℤ)) (N:ℤ)) p‖^2
      ∂((volume.restrict (Set.Ico (0:ℝ) 1)).prod ν)) atTop (𝓝 0) := by
  have hi : Integrable (fun p => ‖F p‖^2) ((volume.restrict (Set.Ico (0:ℝ) 1)).prod ν) := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
  have he := fun s => integrable_error ν hF hf s
  simp_rw [integral_prod_symm _ (he _)]
  have hh := tendsto_integral_of_dominated_convergence
    (fun y => ∫ x in Set.Ico (0:ℝ) 1, ‖F (x,y)‖^2)
    (fun N => (he (Finset.Icc (-(N:ℤ)) (N:ℤ))).integral_prod_right.aestronglyMeasurable)
    hi.integral_prod_right
    (fun N => ?_) (f := fun _ => (0:ℝ)) ?_
  · simpa only [integral_zero] using hh
  · filter_upwards [fibers ν hF hf] with y hy
    rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg fun x => sq_nonneg _)]
    exact IntervalFourierL2.error_le hy _
  · filter_upwards [fibers ν hF hf] with y hy
    exact IntervalFourierL2.tendsto_error hy

/-- Convergence in the actual product L² norm, with the original function class as limit. -/
theorem tendsto_L2 {F : ℝ × β → ℂ} (hF : Measurable F)
    (hf : MemLp F 2 ((volume.restrict (Set.Ico (0:ℝ) 1)).prod ν)) :
    Tendsto (fun N : ℕ => (poly_memLp ν hF hf (Finset.Icc (-(N:ℤ)) (N:ℤ))).toLp _)
      atTop (𝓝 (hf.toLp F)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have he (N : ℕ) :
      ‖(poly_memLp ν hF hf (Finset.Icc (-(N:ℤ)) (N:ℤ))).toLp _ - hf.toLp F‖^2 =
        ∫ p, ‖F p-poly F (Finset.Icc (-(N:ℤ)) (N:ℤ)) p‖^2
          ∂((volume.restrict (Set.Ico (0:ℝ) 1)).prod ν) := by
    rw [← L2MassControl.integral_sq_norm]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub
      ((poly_memLp ν hF hf (Finset.Icc (-(N:ℤ)) (N:ℤ))).toLp _) (hf.toLp F),
      (poly_memLp ν hF hf (Finset.Icc (-(N:ℤ)) (N:ℤ))).coeFn_toLp,hf.coeFn_toLp]
      with p hp hs hfp
    simp only [hp,Pi.sub_apply,hs,hfp,norm_sub_rev]
  have h := tendsto_error ν hF hf
  simp_rw [← he] at h
  simpa only [Real.sqrt_sq_eq_abs,abs_norm,Real.sqrt_zero] using h.sqrt

end DirichletWeylBound.ProductFourierL2
