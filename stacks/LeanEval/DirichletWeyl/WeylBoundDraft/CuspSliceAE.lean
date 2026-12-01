module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CuspCoordinateMeasure
public import LeanEval.DirichletWeyl.WeylBoundDraft.CuspTailEnergy
public import LeanEval.DirichletWeyl.WeylBoundDraft.CuspScaling
public import LeanEval.DirichletWeyl.WeylBoundDraft.CuspEndDisjointness
public import LeanEval.DirichletWeyl.WeylBoundDraft.KloostermanCosets

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.CuspSliceAE
open MeasureTheory CuspCoordinateMeasure CuspTailEnergy CuspScaling CuspEndDisjointness
open scoped ENNReal
variable {q : ℕ} [NeZero q]

/-- Global hyperbolic a.e. equality gives horizontal a.e. equality at almost every positive height. -/
theorem slice_ae {F G : UpperHalfPlane → ℂ} (hF : Measurable F) (hG : Measurable G)
    (h : F =ᵐ[volume] G) (σ : KloostermanCosets.SL2) :
    ∀ᵐ y ∂volume.restrict (Set.Ioi (0:ℝ)),
      slice (q := q) F σ y =ᵐ[volume.restrict (Set.Ico (0:ℝ) 1)] slice (q := q) G σ y := by
  let d : UpperHalfPlane → ℝ≥0∞ := fun z => ENNReal.ofReal (‖F (scaling q σ • z)-G (scaling q σ • z)‖)
  have hd : Measurable d := ((hF.comp (measurable_const_smul _)).sub
    (hG.comp (measurable_const_smul _))).norm.ennreal_ofReal
  have hae : d =ᵐ[volume] 0 := by
    filter_upwards [(tendsto_smul_ae volume (scaling q σ)).eventually h] with z hz
    simp [d,hz]
  have hi : (∫⁻ z in strip 0, d z) = 0 := by
    rw [lintegral_congr_ae (hae.filter_mono (ae_mono Measure.restrict_le_self))]
    simp
  rw [strip_lintegral d hd (by norm_num : (0:ℝ) ≤ 0)] at hi
  let integrand : ℝ × ℝ → ℝ≥0∞ := fun p => ENNReal.ofReal (1/p.2^2) * d (UpperHalfPlane.ofComplex (⟨p.1,p.2⟩:ℂ))
  have hm : Measurable integrand :=
    (measurable_const.div (measurable_snd.pow_const 2)).ennreal_ofReal.mul
      (hd.comp (measurable_ofComplex.comp Complex.measurableEquivRealProd.symm.measurable))
  have hy := (lintegral_eq_zero_iff (hm.lintegral_prod_left' (μ := volume.restrict (Set.Ico (0:ℝ) 1)))).mp hi
  filter_upwards [hy,ae_restrict_mem measurableSet_Ioi] with y hy hypos
  change (∫⁻ x in Set.Ico (0:ℝ) 1, ENNReal.ofReal (1/y^2) *
    d (UpperHalfPlane.ofComplex (⟨x,y⟩:ℂ))) = 0 at hy
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at hy
  change (0:ℝ) < y at hypos
  have hc : ENNReal.ofReal (1/y^2) ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr (by positivity)
  have hz := (mul_eq_zero.mp hy).resolve_left hc
  have hm' : Measurable (fun x : ℝ => d (UpperHalfPlane.ofComplex (⟨x,y⟩:ℂ))) :=
    hd.comp (measurable_ofComplex.comp (Complex.measurableEquivRealProd.symm.measurable.comp (measurable_id.prodMk measurable_const)))
  have he := (lintegral_eq_zero_iff hm').mp hz
  filter_upwards [he] with x hx
  change ENNReal.ofReal (‖slice (q := q) F σ y x-slice (q := q) G σ y x‖) = 0 at hx
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (ENNReal.ofReal_eq_zero.mp hx) (norm_nonneg _)))

/-- Both integrability and actual mean value are independent of the global a.e. representative. -/
theorem means_ae {F G : UpperHalfPlane → ℂ} (hF : Measurable F) (hG : Measurable G)
    (h : F =ᵐ[volume] G) (σ : KloostermanCosets.SL2) :
    ∀ᵐ y ∂volume.restrict (Set.Ioi (0:ℝ)),
      (IntegrableOn (slice (q := q) F σ y) (Set.Ico (0:ℝ) 1) ↔
        IntegrableOn (slice (q := q) G σ y) (Set.Ico (0:ℝ) 1)) ∧
      (∫ x in Set.Ico (0:ℝ) 1, slice (q := q) F σ y x) =
        ∫ x in Set.Ico (0:ℝ) 1, slice (q := q) G σ y x := by
  filter_upwards [slice_ae (q := q) hF hG h σ] with y hy
  exact ⟨integrable_congr hy,integral_congr_ae hy⟩

end DirichletWeylBound.CuspSliceAE
