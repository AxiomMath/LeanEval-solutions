module

public import LeanEval.DirichletWeyl.WeylBoundDraft.PoincareUpperSupport
public import LeanEval.DirichletWeyl.WeylBoundDraft.PoincareDomainL2
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalChannelAdjointMean
public import LeanEval.DirichletWeyl.WeylBoundDraft.CuspSliceAE
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalInfinityZeroMode

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OriginalPoincareUpperSupport
open Complex UpperHalfPlane MeasureTheory Set CompactQuotientL2 EffectiveNebentypus
open CuspidalZeroMode PoincareDomainL2 OriginalChannelAdjointMean
open scoped ComplexConjugate
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (n : ℤ)
  (φ : ℝ → ℂ) (hφ : Continuous φ) {a b : ℝ} (ha : 0 < a)
  (hs : Function.support φ ⊆ Icc a b)

omit [NeZero q] in
lemma representative_ae :
    representative χ (value χ n φ hφ ha hs) =ᵐ[volume] PoincareSeries.series χ n φ := by
  apply (EquivariantDomainL2.ae_domain_iff (character χ)
    (representative_automorphic χ _) (automorphic χ n φ)).mp
  exact (representative_ae_domain χ _).trans (value_ae χ n φ hφ ha hs)

/-- The original canonical mean inherits the literal Poincare upper support, a.e. in positive height. -/
theorem mean_upper_support :
    ∀ᵐ y ∂volume.restrict (Ioi (0:ℝ)), max b (1/a) < y →
      originalMean χ (value χ n φ hφ ha hs) y = 0 := by
  have hlow : ∀ y < a, φ y = 0 := by
    intro y hy
    by_contra h
    exact (not_le_of_gt hy) (hs h).1
  have hc := PoincareSeries.continuous_series χ n φ ha hlow hφ
  have he := CuspSliceAE.means_ae (q := q) (measurable_representative χ _) hc.measurable
    (representative_ae χ n φ hφ ha hs) 1
  filter_upwards [he, ae_restrict_mem measurableSet_Ioi] with y hy hpos
  intro hY
  change HorizontalMeanPairing.mean _ y = 0
  rw [OriginalMeanLocal.mean_eq, hy.2]
  have hz : (∫ x in Ico (0:ℝ) 1, CuspTailEnergy.slice (q := q)
      (PoincareSeries.series χ n φ) 1 y x) = 0 := by
    apply integral_eq_zero_of_ae
    exact ae_of_all _ (fun x => by
      simp only [CuspTailEnergy.slice,OriginalInfinityZeroMode.scaling_one,one_smul]
      apply PoincareUpperSupport.series_eq_zero χ n φ ha hs
      simpa only [ofComplex_apply_of_im_pos (show 0 < (⟨x,y⟩:ℂ).im from hpos),UpperHalfPlane.mk_im] using hY)
  rw [hz, map_zero]

/-- The actual logarithmic channel-adjoint profile is supported above by the log of the explicit height. -/
theorem restriction_upper_support (hχ : χ^2 ≠ 1) :
    ∀ᵐ r ∂volume, Real.log (max b (1/a)) < r →
      OriginalChannelProjection.restriction χ hχ (value χ n φ hφ ha hs) r = 0 := by
  have hB : 0 < max b (1/a) := lt_of_lt_of_le (one_div_pos.mpr ha) (le_max_right _ _)
  have hm := LogarithmicMeasure.quasi_exp.ae (mean_upper_support χ n φ hφ ha hs)
  filter_upwards [OriginalChannelAdjointMean.restriction_ae χ hχ (value χ n φ hφ ha hs),hm]
    with r hr hm
  intro h
  have hb : max b (1/a) < Real.exp r := by
    rw [← Real.exp_log hB]
    exact Real.exp_lt_exp.mpr h
  rw [hr]
  simp only [LogarithmicL2Functions.lift,hm hb,map_zero,zero_div,mul_zero]

end DirichletWeylBound.OriginalPoincareUpperSupport
