module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CuspEndDisjointness
public import LeanEval.DirichletWeyl.WeylBoundDraft.CuspStripMeasure
public import LeanEval.DirichletWeyl.WeylBoundDraft.CuspTailEnergy
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.CuspCoordinateMeasure
open MeasureTheory CuspEndDisjointness CuspStripMeasure CuspTailEnergy CuspScaling
open scoped ENNReal NNReal Pointwise

/-- The standard extension from the upper half-plane is genuinely measurable. -/
theorem measurable_ofComplex : Measurable UpperHalfPlane.ofComplex := by
  apply UpperHalfPlane.measurableEmbedding_coe.measurable_comp_iff.mp
  have he : (fun z : ℂ => (UpperHalfPlane.ofComplex z : ℂ)) =
      (fun z : ℂ => if 0 < z.im then z else ((Classical.choice (inferInstance : Nonempty UpperHalfPlane) : UpperHalfPlane) : ℂ)) := by
    funext z
    rw [UpperHalfPlane.ofComplex_apply_eq_ite]
    split_ifs <;> rfl
  rw [show UpperHalfPlane.coe ∘ (UpperHalfPlane.ofComplex : ℂ → UpperHalfPlane) = _ from he]
  exact Measurable.ite (measurableSet_lt measurable_const Complex.measurable_im) measurable_id measurable_const

/-- Exact nonnegative-integral change of variables for actual hyperbolic volume. -/
theorem hyperbolic_lintegral (f : UpperHalfPlane → ℝ≥0∞) (hf : Measurable f)
    (s : Set UpperHalfPlane) (hs : MeasurableSet s) :
    (∫⁻ z in s, f z) = ∫⁻ w : ℂ in UpperHalfPlane.coe '' s,
      ENNReal.ofReal (1/w.im^2) * f (UpperHalfPlane.ofComplex w) := by
  have hd : Measurable (fun z : UpperHalfPlane =>
      (↑((1 / NNReal.mk z.im z.im_pos.le : ℝ≥0)^2) : ℝ≥0∞)) := by fun_prop
  have hp : MeasurePreserving UpperHalfPlane.coe (volume.comap UpperHalfPlane.coe)
      (volume.restrict (Set.range UpperHalfPlane.coe)) :=
    ⟨UpperHalfPlane.measurable_coe,by rw [UpperHalfPlane.measurableEmbedding_coe.map_comap]⟩
  rw [UpperHalfPlane.volume_def,restrict_withDensity hs,lintegral_withDensity_eq_lintegral_mul _ hd hf]
  have he := hp.setLIntegral_comp_emb UpperHalfPlane.measurableEmbedding_coe
    (fun w : ℂ => ENNReal.ofReal (1/w.im^2) * f (UpperHalfPlane.ofComplex w)) s
  rw [Measure.restrict_restrict (UpperHalfPlane.measurableEmbedding_coe.measurableSet_image.mpr hs),
    Set.inter_eq_self_of_subset_left (Set.image_subset_range _ _)] at he
  rw [← he]
  apply lintegral_congr
  intro z
  simp only [Pi.mul_apply,UpperHalfPlane.ofComplex_apply]
  congr 1
  change (↑((1 / NNReal.mk z.im z.im_pos.le : ℝ≥0)^2) : ℝ≥0∞) = ENNReal.ofReal (1/z.im^2)
  rw [← ENNReal.ofReal_coe_nnreal]
  congr 1
  simp only [NNReal.coe_pow,NNReal.coe_div,NNReal.coe_one,NNReal.coe_mk]
  ring

/-- The exact complex image of a normalized strip of positive cutoff. -/
theorem coe_strip {Y : ℝ} (hY : 0 ≤ Y) : UpperHalfPlane.coe '' strip Y =
    Complex.measurableEquivRealProd ⁻¹' (Set.Ico (0:ℝ) 1 ×ˢ Set.Ioi Y) := by
  ext z
  constructor
  · rintro ⟨w,⟨h0,h1,hY⟩,rfl⟩
    exact ⟨⟨h0,h1⟩,hY⟩
  · rintro ⟨⟨h0,h1⟩,hy⟩
    exact ⟨⟨z,hY.trans_lt hy⟩,⟨h0,h1,hy⟩,rfl⟩

/-- Tonelli on the actual normalized hyperbolic cusp strip. -/
theorem strip_lintegral (f : UpperHalfPlane → ℝ≥0∞) (hf : Measurable f)
    {Y : ℝ} (hY : 0 ≤ Y) :
    (∫⁻ z in strip Y, f z) = ∫⁻ y in Set.Ioi Y, ∫⁻ x in Set.Ico (0:ℝ) 1,
      ENNReal.ofReal (1/y^2) * f (UpperHalfPlane.ofComplex (⟨x,y⟩:ℂ)) := by
  rw [hyperbolic_lintegral f hf _ (measurable_strip Y),coe_strip hY]
  have he := Complex.volume_preserving_equiv_real_prod.symm.setLIntegral_comp_emb
    Complex.measurableEquivRealProd.symm.measurableEmbedding
    (fun w : ℂ => ENNReal.ofReal (1/w.im^2) * f (UpperHalfPlane.ofComplex w))
    (Set.Ico (0:ℝ) 1 ×ˢ Set.Ioi Y)
  rw [MeasurableEquiv.image_symm] at he
  rw [← he]
  change (∫⁻ p : ℝ × ℝ in Set.Ico 0 1 ×ˢ Set.Ioi Y,
    ENNReal.ofReal (1/p.2^2) * f (UpperHalfPlane.ofComplex (⟨p.1,p.2⟩:ℂ))) = _
  rw [Measure.volume_eq_prod,← Measure.prod_restrict]
  apply lintegral_prod_symm
  apply Measurable.aemeasurable
  exact (measurable_const.div (measurable_snd.pow_const 2)).ennreal_ofReal.mul
    (hf.comp (measurable_ofComplex.comp (Complex.measurableEquivRealProd.symm.measurable)))

/-- The normalized tail mass is exactly actual hyperbolic mass of the scaled cusp strip. -/
theorem tailMass_eq_scaled_strip {q : ℕ} [NeZero q] (F : UpperHalfPlane → ℂ)
    (hF : Measurable F) (σ : KloostermanCosets.SL2) {Y : ℝ} (hY : 0 ≤ Y)
    (hs : ∀ y > Y, ContDiff ℝ 1 (slice (q := q) F σ y)) :
    tailMass (q := q) F σ Y = ∫⁻ z in scaling q σ • strip Y, ENNReal.ofReal (‖F z‖^2) := by
  change tailMass (q := q) F σ Y = ∫⁻ z in (fun z : UpperHalfPlane => scaling q σ • z) '' strip Y, ENNReal.ofReal (‖F z‖^2)
  rw [← (scaling_measurePreserving (q := q) σ).setLIntegral_comp_emb
    (measurableEmbedding_const_smul (scaling q σ))]
  have hm : Measurable (fun z : UpperHalfPlane => ENNReal.ofReal (‖F (scaling q σ • z)‖^2)) :=
    ((hF.comp (measurable_const_smul (scaling q σ))).norm.pow_const 2).ennreal_ofReal
  rw [strip_lintegral _ hm hY]
  unfold tailMass
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro y hy
  change ENNReal.ofReal (massDensity F σ y / y^2) =
    ∫⁻ x in Set.Ico (0:ℝ) 1, ENNReal.ofReal (1/y^2) * ENNReal.ofReal (‖slice (q := q) F σ y x‖^2)
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hi : IntegrableOn (fun x => ‖slice (q := q) F σ y x‖^2) (Set.Ico (0:ℝ) 1) :=
    ((hs y hy).continuous.norm.pow 2).continuousOn.integrableOn_Icc.mono_set Set.Ico_subset_Icc_self
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall (fun _ => sq_nonneg _)),
    ← ENNReal.ofReal_mul (by positivity : (0:ℝ) ≤ 1/y^2)]
  congr 1
  rw [integral_Ico_eq_integral_Ioc]
  unfold massDensity
  rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
  ring

end DirichletWeylBound.CuspCoordinateMeasure
