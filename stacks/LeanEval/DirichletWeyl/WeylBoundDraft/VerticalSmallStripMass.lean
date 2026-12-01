module

public import LeanEval.DirichletWeyl.WeylBoundDraft.RapidVerticalPolynomialMass
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory
namespace DirichletWeylBound.VerticalSmallStripMass
open ProductMellin

/-- Full principal polynomial weight on a finite scalar strip from actual transverse
slice masses. The scalar measure contributes its literal length 2R. -/
theorem bound (ρ : Fin 4 → ℝ) (n : ℕ) (F : Space 4×ℝ → ℂ) (hF : Continuous F)
    {R B : ℝ} (hR : 0≤R) (_hB : 0≤B)
    (hs : ∀y∈Icc (-R) R,
      Integrable (fun t : Space 4 => (1+‖verticalLine ρ t‖)^n*‖F (t,y)‖) ∧
      (∫t : Space 4,(1+‖verticalLine ρ t‖)^n*‖F (t,y)‖)≤B) :
    Integrable (fun p : Space 4×ℝ => (1+‖verticalLine ρ p.1‖+|p.2|)^n*‖F p‖)
      (volume.prod (volume.restrict (Icc (-R) R))) ∧
    (∫p : Space 4×ℝ,(1+‖verticalLine ρ p.1‖+|p.2|)^n*‖F p‖
      ∂volume.prod (volume.restrict (Icc (-R) R)))≤2*R*(1+R)^n*B := by
  let W : Space 4×ℝ → ℝ := fun p => (1+‖verticalLine ρ p.1‖+|p.2|)^n*‖F p‖
  have hcline : Continuous (verticalLine ρ) := continuous_pi (fun i => continuous_const.add
    ((Complex.continuous_ofReal.comp (contDiff_coordinate i).continuous).mul continuous_const))
  have hW : Continuous W :=
    ((((continuous_const.add (hcline.comp continuous_fst).norm).add continuous_snd.abs).pow n).mul hF.norm)
  have hn (p : Space 4×ℝ) : 0≤W p := by dsimp [W];positivity
  have hrow (y : ℝ) (hy : y∈Icc (-R) R) : Integrable (fun t : Space 4 => W (t,y)) ∧
      (∫t : Space 4,W (t,y))≤(1+R)^n*B := by
    have hpoint (t : Space 4) : W (t,y)≤(1+R)^n*((1+‖verticalLine ρ t‖)^n*‖F (t,y)‖) := by
      have hbase : 1+‖verticalLine ρ t‖+|y|≤(1+R)*(1+‖verticalLine ρ t‖) := by
        have hya := abs_le.mpr hy
        nlinarith [norm_nonneg (verticalLine ρ t)]
      calc
        _ ≤ ((1+R)*(1+‖verticalLine ρ t‖))^n*‖F (t,y)‖ := by dsimp [W];gcongr
        _ = _ := by rw [mul_pow];ring
    have hrowc : Continuous (fun t : Space 4 => W (t,y)) := hW.comp (continuous_id.prodMk continuous_const)
    have hi := ((hs y hy).1.const_mul ((1+R)^n)).mono'
      hrowc.aestronglyMeasurable
      (Filter.Eventually.of_forall (fun t => by rw [Real.norm_of_nonneg (hn _)];exact hpoint t))
    refine ⟨hi,?_⟩
    calc
      _ ≤ ∫t : Space 4,(1+R)^n*((1+‖verticalLine ρ t‖)^n*‖F (t,y)‖) :=
        integral_mono hi ((hs y hy).1.const_mul _) hpoint
      _ = (1+R)^n*(∫t : Space 4,(1+‖verticalLine ρ t‖)^n*‖F (t,y)‖) := integral_const_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (hs y hy).2 (by positivity)
  have he (y : ℝ) : (∫t : Space 4,‖W (t,y)‖)=(∫t : Space 4,W (t,y)) := by
    apply integral_congr_ae
    filter_upwards [] with t
    exact Real.norm_of_nonneg (hn _)
  have hmi : AEStronglyMeasurable (fun y : ℝ => ∫t : Space 4,‖W (t,y)‖)
      (volume.restrict (Icc (-R) R)) :=
    (hW.aestronglyMeasurable (μ := volume.prod (volume.restrict (Icc (-R) R)))).norm.prod_swap.integral_prod_right'
  have hiB : IntegrableOn (fun _ : ℝ => (1+R)^n*B) (Icc (-R) R) :=
    integrableOn_const isCompact_Icc.measure_lt_top.ne
  have hmI : IntegrableOn (fun y : ℝ => ∫t : Space 4,‖W (t,y)‖) (Icc (-R) R) :=
    hiB.mono' hmi (by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
      rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _)),he]
      exact (hrow y hy).2)
  have hi : Integrable W (volume.prod (volume.restrict (Icc (-R) R))) :=
    (integrable_prod_iff' hW.aestronglyMeasurable).mpr ⟨by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
      exact (hrow y hy).1,hmI⟩
  refine ⟨hi,?_⟩
  calc
    _ = ∫y in Icc (-R) R,∫t : Space 4,W (t,y) := integral_prod_symm _ hi
    _ ≤ ∫_y in Icc (-R) R,(1+R)^n*B :=
      setIntegral_mono_on hi.integral_prod_right hiB measurableSet_Icc (fun y hy => (hrow y hy).2)
    _ = _ := by
      rw [setIntegral_const,Real.volume_real_Icc_of_le (by linarith),smul_eq_mul]
      ring

end DirichletWeylBound.VerticalSmallStripMass
