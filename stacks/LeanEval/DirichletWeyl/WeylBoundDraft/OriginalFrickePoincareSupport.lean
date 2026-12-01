module

public import LeanEval.DirichletWeyl.WeylBoundDraft.FrickePoincareUpperSupport
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalPoincareUpperSupport
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalFricke

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OriginalFrickePoincareSupport
open Complex UpperHalfPlane MeasureTheory Set CompactQuotientL2 EffectiveNebentypus
open CuspidalZeroMode PoincareDomainL2 OriginalChannelAdjointMean
open scoped ComplexConjugate
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (n : ℤ)
  (φ : ℝ → ℂ) (hφ : Continuous φ) {a b : ℝ} (ha : 0<a)
  (hs : Function.support φ⊆Icc a b)

/-- The genuine original representative of Wq(Pn), transported through the measure-preserving action. -/
lemma representative_ae :
    representative (χ⁻¹) (OriginalFricke.operator χ (value χ n φ hφ ha hs)) =ᵐ[volume]
      fun z => PoincareSeries.series χ n φ (FrickeMatrix.W q • z) := by
  apply (OriginalFricke.operator_representative χ (value χ n φ hφ ha hs)).trans
  exact (measurePreserving_smul (FrickeMatrix.W q) volume).quasiMeasurePreserving.ae_eq_comp
    (OriginalPoincareUpperSupport.representative_ae χ n φ hφ ha hs)

lemma mean_upper_support (hq : q≠1) :
    ∀ᵐ y ∂volume.restrict (Ioi (0:ℝ)), 1/((q:ℝ)*a)<y →
      originalMean (χ⁻¹) (OriginalFricke.operator χ (value χ n φ hφ ha hs)) y=0 := by
  have hlow : ∀ y<a, φ y=0 := by
    intro y hy
    by_contra h
    exact (not_le_of_gt hy) (hs h).1
  have hc := (PoincareSeries.continuous_series χ n φ ha hlow hφ).comp
    (continuous_const_smul (FrickeMatrix.W q))
  have he := CuspSliceAE.means_ae (q:=q) (measurable_representative (χ⁻¹) _) hc.measurable
    (representative_ae χ n φ hφ ha hs) 1
  filter_upwards [he,ae_restrict_mem measurableSet_Ioi] with y hy hpos
  intro hY
  change HorizontalMeanPairing.mean _ y=0
  rw [OriginalMeanLocal.mean_eq,hy.2]
  have hz : (∫ x in Ico (0:ℝ) 1, CuspTailEnergy.slice (q:=q)
      (fun z => PoincareSeries.series χ n φ (FrickeMatrix.W q • z)) 1 y x)=0 := by
    apply integral_eq_zero_of_ae
    exact ae_of_all _ (fun x => by
      simp only [CuspTailEnergy.slice,OriginalInfinityZeroMode.scaling_one,one_smul]
      apply FrickePoincareUpperSupport.series_eq_zero hq χ n φ ha hs
      simpa only [ofComplex_apply_of_im_pos (show 0<(⟨x,y⟩:ℂ).im from hpos),UpperHalfPlane.mk_im] using hY)
  simpa only [Function.comp_def,map_zero] using congrArg conj hz

/-- The actual opposite-character restriction of the original Fricke vector has the required half-line support. -/
lemma restriction_upper_support (hq : q≠1) (hχ : (χ⁻¹)^2≠1) :
    ∀ᵐ r ∂volume, Real.log (1/((q:ℝ)*a))<r →
      OriginalChannelProjection.restriction (χ⁻¹) hχ
        (OriginalFricke.operator χ (value χ n φ hφ ha hs)) r=0 := by
  have hqpos : (0:ℝ)<q := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  have hB : 0<1/((q:ℝ)*a) := one_div_pos.mpr (mul_pos hqpos ha)
  have hm := LogarithmicMeasure.quasi_exp.ae (mean_upper_support χ n φ hφ ha hs hq)
  filter_upwards [OriginalChannelAdjointMean.restriction_ae (χ⁻¹) hχ
    (OriginalFricke.operator χ (value χ n φ hφ ha hs)),hm] with r hr hm
  intro h
  have hb : 1/((q:ℝ)*a)<Real.exp r := by
    rw [←Real.exp_log hB]
    exact Real.exp_lt_exp.mpr h
  rw [hr]
  simp only [LogarithmicL2Functions.lift,hm hb,map_zero,zero_div,mul_zero]

end DirichletWeylBound.OriginalFrickePoincareSupport
