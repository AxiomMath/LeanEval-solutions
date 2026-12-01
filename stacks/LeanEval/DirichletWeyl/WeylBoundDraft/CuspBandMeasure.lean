module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CuspCoordinateMeasure
public import LeanEval.DirichletWeyl.WeylBoundDraft.CuspScaling
public import LeanEval.DirichletWeyl.WeylBoundDraft.CuspStripMeasure
public import LeanEval.DirichletWeyl.WeylBoundDraft.KloostermanCosets
public import Mathlib.MeasureTheory.Integral.Prod

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.CuspBandMeasure
open MeasureTheory CuspCoordinateMeasure CuspScaling CuspStripMeasure
open scoped ENNReal Pointwise

/-- A closed normalized coordinate rectangle, bounded away from the real axis. -/
def box (a b : ℝ) : Set UpperHalfPlane := {z | z.re ∈ Set.Icc (0:ℝ) 1 ∧ z.im ∈ Set.Icc a b}

def band (a b : ℝ) : Set UpperHalfPlane := {z | z.re ∈ Set.Ico (0:ℝ) 1 ∧ z.im ∈ Set.Icc a b}

def bandMeasure (a b : ℝ) : Measure (ℝ × ℝ) :=
  (volume.restrict (Set.Ico (0:ℝ) 1)).prod (volume.restrict (Set.Icc a b))

instance finiteBand (a b : ℝ) : IsFiniteMeasure (bandMeasure a b) := by
  unfold bandMeasure
  infer_instance

theorem measurable_band (a b : ℝ) : MeasurableSet (band a b) :=
  (UpperHalfPlane.continuous_re.measurable measurableSet_Ico).inter
    (UpperHalfPlane.continuous_im.measurable measurableSet_Icc)

theorem coe_box {a b : ℝ} (ha : 0 < a) : UpperHalfPlane.coe '' box a b =
    Complex.equivRealProdCLM.toHomeomorph ⁻¹' (Set.Icc (0:ℝ) 1 ×ˢ Set.Icc a b) := by
  ext z
  constructor
  · rintro ⟨w,hw,rfl⟩
    exact hw
  · rintro ⟨hx,hy⟩
    exact ⟨⟨z,ha.trans_le hy.1⟩,⟨hx,hy⟩,rfl⟩

theorem box_compact {a b : ℝ} (ha : 0 < a) : IsCompact (box a b) := by
  rw [UpperHalfPlane.isEmbedding_coe.isCompact_iff,coe_box ha]
  exact Complex.equivRealProdCLM.toHomeomorph.isCompact_preimage.mpr (isCompact_Icc.prod isCompact_Icc)

theorem coe_band {a b : ℝ} (ha : 0 < a) : UpperHalfPlane.coe '' band a b =
    Complex.measurableEquivRealProd ⁻¹' (Set.Ico (0:ℝ) 1 ×ˢ Set.Icc a b) := by
  ext z
  constructor
  · rintro ⟨w,hw,rfl⟩
    exact hw
  · rintro ⟨hx,hy⟩
    exact ⟨⟨z,ha.trans_le hy.1⟩,⟨hx,hy⟩,rfl⟩

/-- Exact hyperbolic weighted product measure on a bounded cusp band. -/
theorem band_lintegral (f : UpperHalfPlane → ℝ≥0∞) (hf : Measurable f)
    {a b : ℝ} (ha : 0 < a) :
    (∫⁻ z in band a b, f z) = ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (1/p.2^2) *
      f (UpperHalfPlane.ofComplex (⟨p.1,p.2⟩:ℂ)) ∂bandMeasure a b := by
  rw [hyperbolic_lintegral f hf _ (measurable_band a b),coe_band ha]
  have he := Complex.volume_preserving_equiv_real_prod.symm.setLIntegral_comp_emb
    Complex.measurableEquivRealProd.symm.measurableEmbedding
    (fun w : ℂ => ENNReal.ofReal (1/w.im^2) * f (UpperHalfPlane.ofComplex w))
    (Set.Ico (0:ℝ) 1 ×ˢ Set.Icc a b)
  rw [MeasurableEquiv.image_symm] at he
  rw [← he]
  change (∫⁻ p : ℝ × ℝ in Set.Ico 0 1 ×ˢ Set.Icc a b,
    ENNReal.ofReal (1/p.2^2) * f (UpperHalfPlane.ofComplex (⟨p.1,p.2⟩:ℂ))) = _
  rw [Measure.volume_eq_prod,← Measure.prod_restrict]
  rfl

theorem ae_band (a b : ℝ) : ∀ᵐ p ∂bandMeasure a b,
    p.1 ∈ Set.Ico (0:ℝ) 1 ∧ p.2 ∈ Set.Icc a b := by
  unfold bandMeasure
  rw [Measure.prod_restrict]
  exact ae_restrict_mem (measurableSet_Ico.prod measurableSet_Icc)

/-- Unweighted chart mass is controlled by genuine mass on a compact scaled rectangle. -/
theorem coordinate_mass_le {q : ℕ} [NeZero q] (F : UpperHalfPlane → ℂ) (hF : Measurable F)
    (σ : KloostermanCosets.SL2) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (∫⁻ p : ℝ × ℝ, ENNReal.ofReal (‖F (scaling q σ • UpperHalfPlane.ofComplex (⟨p.1,p.2⟩:ℂ))‖^2)
      ∂bandMeasure a b) ≤ ENNReal.ofReal (b^2) *
      ∫⁻ z in scaling q σ • box a b, ENNReal.ofReal (‖F z‖^2) := by
  let f : UpperHalfPlane → ℝ≥0∞ := fun z => ENNReal.ofReal (‖F (scaling q σ • z)‖^2)
  have hfm : Measurable f := ((hF.comp (measurable_const_smul _)).norm.pow_const 2).ennreal_ofReal
  have hs : (∫⁻ z in scaling q σ • box a b, ENNReal.ofReal (‖F z‖^2)) = ∫⁻ z in box a b, f z := by
    change (∫⁻ z in (fun z : UpperHalfPlane => scaling q σ • z) '' box a b, ENNReal.ofReal (‖F z‖^2)) = _
    exact ((scaling_measurePreserving (q := q) σ).setLIntegral_comp_emb
      (measurableEmbedding_const_smul (scaling q σ)) _ _).symm
  rw [hs]
  apply le_trans _ (mul_le_mul' le_rfl (lintegral_mono_set (show band a b ⊆ box a b from
    fun z hz => ⟨⟨hz.1.1,hz.1.2.le⟩,hz.2⟩)))
  rw [band_lintegral f hfm ha,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  filter_upwards [ae_band a b] with p hp
  have hy : 0 < p.2 := ha.trans_le hp.2.1
  have hb : 0 < b := ha.trans_le hab
  have he : (1:ℝ≥0∞) ≤ ENNReal.ofReal (b^2) * ENNReal.ofReal (1/p.2^2) := by
    rw [← ENNReal.ofReal_mul (sq_nonneg b),← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    have hsq : p.2^2 ≤ b^2 := by nlinarith [hp.2.2]
    rw [mul_one_div]
    exact (le_div_iff₀ (sq_pos_of_pos hy)).mpr (by simpa using hsq)
  change f (UpperHalfPlane.ofComplex (⟨p.1,p.2⟩:ℂ)) ≤
    ENNReal.ofReal (b^2) * (ENNReal.ofReal (1/p.2^2) * f (UpperHalfPlane.ofComplex (⟨p.1,p.2⟩:ℂ)))
  simpa only [one_mul,mul_assoc] using mul_le_mul' he (le_rfl : f (UpperHalfPlane.ofComplex (⟨p.1,p.2⟩:ℂ)) ≤ _)

end DirichletWeylBound.CuspBandMeasure
