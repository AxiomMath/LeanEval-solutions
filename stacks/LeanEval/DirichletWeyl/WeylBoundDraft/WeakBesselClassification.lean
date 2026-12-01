module

public import LeanEval.DirichletWeyl.WeylBoundDraft.DecayingSolutionClassification
public import LeanEval.DirichletWeyl.WeylBoundDraft.WeakSecondOrderRegularity
public import LeanEval.DirichletWeyl.WeylBoundDraft.BesselKGrowingAsymptotic

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.WeakBesselClassification
open Set Filter MeasureTheory CompactPositiveTest BesselKSpatialJets BesselKGrowingCompanion
open scoped Topology ENNReal

theorem continuousOn_potential (ν : ℂ) (a : ℝ) : ContinuousOn (potential ν a) (Ioi 0) := by
  exact continuousOn_const.add (continuousOn_const.div
    (Complex.continuous_ofReal.continuousOn.pow 2)
    (fun y hy => pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (ne_of_gt hy))))

/-- The original radial K profile spans every classical solution with finite actual weighted L² tail. -/
theorem classical (ν : ℂ) {a : ℝ} (ha : 0 < a) {u u₁ : ℝ → ℂ}
    (hu : ∀ y > 0, HasDerivAt u (u₁ y) y)
    (hu₁ : ∀ y > 0, HasDerivAt u₁ (potential ν a y*u y) y)
    {B : ℝ} (hfin : (∫⁻ y in Ioi B, ENNReal.ofReal (‖u y‖^2/y^2)) < ∞) :
    ∃ C : ℂ, ∀ y > 0, u y = C * radial ν a y := by
  obtain ⟨Y,hY,hn⟩ := exists_nonzero_tail ν ha
  have hrad (y : ℝ) (hy : 0 < y) :
      HasDerivAt (radial1 ν a) (potential ν a y*radial ν a y) y := by
    rw [← radial2_eq_potential ν ha hy]
    exact hasDerivAt_radial1 ν ha hy
  have hd : (1/(2*(a:ℂ)*(leadingConstant a:ℂ))) ≠ 0 := by
    apply one_div_ne_zero
    exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr ha.ne'))
      (Complex.ofReal_ne_zero.mpr (leadingConstant_pos ha).ne')
  apply DecayingSolutionClassification.classify ha hY.le (continuousOn_potential ν a) hu hu₁
    (fun y hy => hasDerivAt_radial ν ha hy) hrad
    (fun y hy => hasDerivAt_growing ν ha hY hn hy)
    (fun y hy => hasDerivAt_growing1 ν ha hY hn hy)
    (b := Y+1) (by linarith)
    (show SecondOrderWronskian.wronskian (growing ν a Y) (growing1 ν a Y)
      (radial ν a) (radial1 ν a) (Y+1) = 1 from growing_wronskian ν (hn _ (by linarith)))
    (BesselKLargeAsymptotic.tendsto_exp_mul_radial ν ha)
    (by simpa only [neg_mul] using tendsto_scaled_growing ν ha hY hn) hd hfin

/-- Genuine weak Bessel classification for a locally integrable function, with no regularity or
selection principle assumed: the result uses the ORIGINAL Bessel K integral. -/
theorem weak (ν : ℂ) {a : ℝ} (ha : 0 < a) {m : ℝ → ℂ}
    (hm : LocallyIntegrableOn m (Ioi 0))
    (hw : ∀ η : ℝ → ℝ, Good η →
      (∫ y, deriv (deriv η) y • m y) = ∫ y, η y • (potential ν a y*m y))
    (hfin : (∫⁻ y in Ioi (1:ℝ), ENNReal.ofReal (‖m y‖^2/y^2)) < ∞) :
    ∃ C : ℂ, m =ᵐ[volume.restrict (Ioi (0:ℝ))]
      (fun y => C * ((Real.sqrt y:ℂ)*BesselK.K ν (a*y))) := by
  obtain ⟨f,hf,he,hfd⟩ := WeakSecondOrderRegularity.exists_classical hm (continuousOn_potential ν a) hw
  have hd (y : ℝ) (hy : 0 < y) : HasDerivAt f (deriv f y) y :=
    ((hf.differentiableOn (by norm_num)).differentiableAt (Ioi_mem_nhds hy)).hasDerivAt
  have het := he.filter_mono (ae_mono (Measure.restrict_mono (Ioi_subset_Ioi zero_le_one) le_rfl))
  have hi : (∫⁻ y in Ioi (1:ℝ), ENNReal.ofReal (‖f y‖^2/y^2)) < ∞ := by
    have hei : (∫⁻ y in Ioi (1:ℝ), ENNReal.ofReal (‖m y‖^2/y^2)) =
        ∫⁻ y in Ioi (1:ℝ), ENNReal.ofReal (‖f y‖^2/y^2) :=
      lintegral_congr_ae (het.mono (fun y hy => by dsimp; rw [hy]))
    rwa [← hei]
  obtain ⟨C,hC⟩ := classical ν ha hd hfd hi
  refine ⟨C,?_⟩
  filter_upwards [he,ae_restrict_mem measurableSet_Ioi] with y hy hyp
  rw [hy,hC y hyp,radial_eq ν a hyp]

end DirichletWeylBound.WeakBesselClassification
