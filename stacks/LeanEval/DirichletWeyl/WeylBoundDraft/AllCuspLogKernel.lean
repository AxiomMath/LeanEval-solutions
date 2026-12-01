module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspKernelTerms
public import LeanEval.DirichletWeyl.WeylBoundDraft.CompactHorizontalIntegral
public import LeanEval.DirichletWeyl.WeylBoundDraft.CuspSliceAE
public import LeanEval.DirichletWeyl.WeylBoundDraft.LogarithmicMeasure

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AllCuspLogKernel
open Complex MeasureTheory AllCuspLogPackets AllCuspKernelTerms CompactPoincareFiniteKernel
open scoped ComplexConjugate
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

lemma continuous_point (i : SingularCusp χ) : Continuous (fun p : ℝ × ℝ => point χ i p.1 p.2) := by
  unfold point
  exact (continuous_const_smul _).comp
    ((Complex.equivRealProdCLM.symm.continuous.comp
      (continuous_fst.prodMk (Real.continuous_exp.comp continuous_snd))).upperHalfPlaneMk _)

lemma continuous_term (i j : SingularCusp χ) (g : AllCuspComplexLogPackets.Test)
    (a : HyperbolicQuotient.effectiveGamma0 q) :
    Continuous (fun p : ℝ × ℝ => term χ i j g a p.1 p.2) := by
  simp_rw [term_eq]
  exact (continuous_const.mul (CompactPoincareSeries.continuous_term q
    (AllCuspComplexLogPackets.seed χ j g).property.2.continuous a)).comp (continuous_point χ i)

/-- Compact observation bands have a single genuine finite group transporter set. -/
def activeBand (i j : SingularCusp χ) (g : AllCuspComplexLogPackets.Test) (s t : ℝ) :
    Finset (HyperbolicQuotient.effectiveGamma0 q) :=
  active (AllCuspComplexLogPackets.seed χ j g).val (AllCuspComplexLogPackets.seed χ j g).property.1
    ((fun p : ℝ × ℝ => point χ i p.1 p.2) '' (Set.Icc 0 1 ×ˢ Set.Icc s t))
    ((isCompact_Icc.prod isCompact_Icc).image (continuous_point χ i))

lemma term_zero_off_band (i j : SingularCusp χ) (g : AllCuspComplexLogPackets.Test)
    {s t x r : ℝ} (hx : x ∈ Set.Icc 0 1) (hr : r ∈ Set.Icc s t)
    (a : HyperbolicQuotient.effectiveGamma0 q) (ha : a ∉ activeBand χ i j g s t) :
    term χ i j g a x r=0 := by
  rw [term_eq]
  exact term_zero (EffectiveNebentypus.character χ)
    (AllCuspComplexLogPackets.seed χ j g).val (AllCuspComplexLogPackets.seed χ j g).property.1
    ((fun p : ℝ × ℝ => point χ i p.1 p.2) '' (Set.Icc 0 1 ×ˢ Set.Icc s t))
    ((isCompact_Icc.prod isCompact_Icc).image (continuous_point χ i))
    ⟨(x,r),⟨hx,hr⟩,rfl⟩ a ha

/-- Literal horizontal integral of one genuine transformed Poincare term. -/
def horizontalTerm (i j : SingularCusp χ) (g : AllCuspComplexLogPackets.Test)
    (a : HyperbolicQuotient.effectiveGamma0 q) (r : ℝ) : ℂ :=
  (Real.exp (-r/2):ℂ) * ∫ x in (0:ℝ)..1, conj (term χ i j g a x r)

lemma horizontalTerm_zero_off_band (i j : SingularCusp χ) (g : AllCuspComplexLogPackets.Test)
    {s t r : ℝ} (hr : r ∈ Set.Icc s t) (a : HyperbolicQuotient.effectiveGamma0 q)
    (ha : a ∉ activeBand χ i j g s t) : horizontalTerm χ i j g a r=0 := by
  unfold horizontalTerm
  have he : (∫ x in (0:ℝ)..1, conj (term χ i j g a x r))=0 := by
    calc
     _ = ∫ x in (0:ℝ)..1, (0:ℂ) := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [Set.uIcc_of_le (by norm_num : (0:ℝ)≤1)] at hx
      simp only [term_zero_off_band χ i j g hx hr a ha,map_zero]
     _ = 0 := intervalIntegral.integral_zero
  rw [he,mul_zero]

lemma continuous_horizontalTerm (i j : SingularCusp χ) (g : AllCuspComplexLogPackets.Test)
    (a : HyperbolicQuotient.effectiveGamma0 q) : Continuous (horizontalTerm χ i j g a) := by
  exact (Complex.continuous_ofReal.comp
    (Real.continuous_exp.comp (continuous_id.neg.div_const 2))).mul
    (CompactHorizontalIntegral.continuous_conj_mean (continuous_term χ i j g a))

/-- The literal scalar logarithmic cross-cusp kernel, before any Mellin continuation. -/
def kernel (i j : SingularCusp χ) (g : AllCuspComplexLogPackets.Test) (r : ℝ) : ℂ :=
  ∑' a, horizontalTerm χ i j g a r

lemma kernel_eq_sum (i j : SingularCusp χ) (g : AllCuspComplexLogPackets.Test)
    {s t r : ℝ} (hr : r ∈ Set.Icc s t) :
    kernel χ i j g r=∑ a ∈ activeBand χ i j g s t, horizontalTerm χ i j g a r :=
  tsum_eq_sum (horizontalTerm_zero_off_band χ i j g hr)

/-- Finite-support interchange of the genuine horizontal integral and full group sum. -/
theorem kernel_eq_series_mean (i j : SingularCusp χ) (g : AllCuspComplexLogPackets.Test) (r : ℝ) :
    kernel χ i j g r = (Real.exp (-r/2):ℂ) *
      HorizontalMeanPairing.mean (fun z => AllCuspComplexSeries.series χ j g
        (CuspScaling.scaling q (RationalCuspAtlas.matrix i.val) • z)) (Real.exp r) := by
  rw [kernel_eq_sum χ i j g (show r ∈ Set.Icc r r from ⟨le_rfl,le_rfl⟩)]
  simp only [horizontalTerm,← Finset.mul_sum]
  congr 1
  have hi (a : HyperbolicQuotient.effectiveGamma0 q) :
      IntervalIntegrable (fun x => conj (term χ i j g a x r)) volume 0 1 :=
    (Complex.continuous_conj.comp ((continuous_term χ i j g a).comp
      (continuous_id.prodMk (continuous_const : Continuous (fun _ : ℝ => r))))).intervalIntegrable 0 1
  rw [← intervalIntegral.integral_finsetSum (fun a _ => hi a)]
  unfold HorizontalMeanPairing.mean
  apply intervalIntegral.integral_congr
  intro x hx
  rw [Set.uIcc_of_le (by norm_num : (0:ℝ)≤1)] at hx
  simp only [UpperHalfPlane.ofComplex_apply_of_im_pos (show 0 < (⟨x,Real.exp r⟩:ℂ).im from Real.exp_pos r)]
  change (∑ a ∈ activeBand χ i j g r r, conj (term χ i j g a x r)) =
    conj (AllCuspComplexSeries.series χ j g (point χ i x r))
  rw [series_point]
  rw [tsum_eq_sum (term_zero_off_band χ i j g hx ⟨le_rfl,le_rfl⟩)]
  simp only [map_sum]

/-- Actual canonical L² log means agree a.e. with this literal scalar series kernel. -/
theorem logMean_packet_ae (i j : SingularCusp χ) (g : AllCuspComplexLogPackets.Test) :
    AllCuspLogPairing.logMean χ (AllCuspComplexLogPackets.packet χ j g) i =ᵐ[volume]
      kernel χ i j g := by
  have he := CuspSliceAE.slice_ae (q:=q)
    (CuspidalZeroMode.measurable_representative χ _)
    (AllCuspComplexSeries.continuous_series χ j g).measurable
    (AllCuspComplexSeries.representative_ae χ j g) (RationalCuspAtlas.matrix i.val)
  filter_upwards [LogarithmicMeasure.quasi_exp.ae he] with r hr
  rw [kernel_eq_series_mean]
  unfold AllCuspLogPairing.logMean
  congr 1
  unfold HorizontalMeanPairing.mean
  rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1),
    intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1),← integral_Ico_eq_integral_Ioc,
    ← integral_Ico_eq_integral_Ioc]
  apply integral_congr_ae
  exact hr.fun_comp conj

/-- The actual cross-cusp logarithmic scalar kernel is integrable against every compact test. -/
lemma integrable_pair (i j : SingularCusp χ) (g h : AllCuspComplexLogPackets.Test) :
    Integrable (fun r => h.val r * kernel χ i j g r) := by
  apply (AllCuspComplexLogPackets.integrable_pair χ (AllCuspComplexLogPackets.packet χ j g) i h).congr
  filter_upwards [logMean_packet_ae χ i j g] with r hr
  rw [hr]

/-- Exact actual packet Gram in its literal cross-cusp scalar kernel form. -/
theorem inner_packet (i j : SingularCusp χ) (g h : AllCuspComplexLogPackets.Test) :
    inner ℂ (AllCuspComplexLogPackets.packet χ j g) (AllCuspComplexLogPackets.packet χ i h)=
      ∫ r, h.val r * kernel χ i j g r := by
  rw [AllCuspComplexLogPackets.inner_packet]
  apply integral_congr_ae
  filter_upwards [logMean_packet_ae χ i j g] with r hr
  rw [hr]

end DirichletWeylBound.AllCuspLogKernel
