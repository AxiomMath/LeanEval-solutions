module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CuspCoordinateMeasure
public import LeanEval.DirichletWeyl.WeylBoundDraft.RealL2Mass
public import Mathlib.Analysis.Normed.Group.Bounded

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.CompactCoreL2Control
open MeasureTheory
open scoped ENNReal

/-- The actual hyperbolic density is bounded on every compact upstairs core. -/
theorem density_bound (K : Set UpperHalfPlane) (hK : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ K, 1 / z.im ^ 2 ≤ C := by
  have hc : Continuous (fun z : UpperHalfPlane => 1 / z.im ^ 2) :=
    continuous_const.div (UpperHalfPlane.continuous_im.pow 2) (fun z => pow_ne_zero 2 z.im_pos.ne')
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max C 0,le_max_right _ _,fun z hz => ?_⟩
  exact (le_abs_self _).trans ((hC z hz).trans (le_max_left _ _))

/-- A compact upstairs hyperbolic mass is controlled by the flat real and imaginary L² values.
The a.e. restriction equality is explicit and is supplied by genuine graph localization. -/
theorem mass_le_real_imag {K : Set UpperHalfPlane} (hK : IsCompact K)
    (F : UpperHalfPlane → ℂ) (hF : Measurable F) {C : ℝ} (hC : 0 ≤ C)
    (hden : ∀ z ∈ K, 1 / z.im ^ 2 ≤ C)
    (a b : Lp ℝ 2 (volume : Measure ℂ))
    (ha : ∀ᵐ w ∂volume.restrict (UpperHalfPlane.coe '' K),
      a w = (F (UpperHalfPlane.ofComplex w)).re)
    (hb : ∀ᵐ w ∂volume.restrict (UpperHalfPlane.coe '' K),
      b w = (F (UpperHalfPlane.ofComplex w)).im) :
    (∫⁻ z in K, ENNReal.ofReal (‖F z‖ ^ 2)) ≤
      ENNReal.ofReal (C * (‖a‖ ^ 2 + ‖b‖ ^ 2)) := by
  have hKm := hK.measurableSet
  have hLm := UpperHalfPlane.measurableEmbedding_coe.measurableSet_image.mpr hKm
  rw [CuspCoordinateMeasure.hyperbolic_lintegral _ ((hF.norm.pow_const 2).ennreal_ofReal) K hKm]
  calc
    _ ≤ ∫⁻ w : ℂ in UpperHalfPlane.coe '' K,
        ENNReal.ofReal C * (ENNReal.ofReal (‖a w‖ ^ 2) + ENNReal.ofReal (‖b w‖ ^ 2)) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem hLm,ha,hb] with w hw haw hbw
      obtain ⟨z,hz,rfl⟩ := hw
      apply mul_le_mul'
      · exact ENNReal.ofReal_le_ofReal (hden z hz)
      · rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),haw,hbw]
        apply ENNReal.ofReal_le_ofReal
        simp only [Real.norm_eq_abs, sq_abs]
        rw [Complex.sq_norm,Complex.normSq_apply]
        simp only [pow_two,le_refl]
    _ ≤ ∫⁻ w : ℂ,
        ENNReal.ofReal C * (ENNReal.ofReal (‖a w‖ ^ 2) + ENNReal.ofReal (‖b w‖ ^ 2)) :=
      by simpa only [Measure.restrict_univ] using lintegral_mono_set (Set.subset_univ _)
    _ = _ := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_add_left ((Lp.stronglyMeasurable a).measurable.norm.pow_const 2).ennreal_ofReal,
        RealL2Mass.lintegral_sq_norm,RealL2Mass.lintegral_sq_norm,
        ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),← ENNReal.ofReal_mul hC]

end DirichletWeylBound.CompactCoreL2Control
