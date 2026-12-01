module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspResidualHalfLineFold

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AllCuspResidualDomination
open Complex MeasureTheory Set
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

lemma low_selected_nonneg (T t : ℝ) :
    0≤((2*Real.pi:ℂ)⁻¹*InfiniteWeightedAFESpectral.sixth T χ t).re := by
  have hc : (2*Real.pi:ℂ)⁻¹=(↑((2*Real.pi:ℝ)⁻¹):ℂ) := by push_cast;rfl
  rw [hc,InfiniteWeightedAFESpectral.sixth]
  simp only [mul_re,ofReal_re,ofReal_im,mul_zero,zero_mul,sub_zero]
  exact mul_nonneg (inv_nonneg.mpr (mul_nonneg (by norm_num) Real.pi_pos.le)) (mul_nonneg (SpectralTest.lowTest_real_nonneg T t)
    (FrickeOrientedMoment.nonneg χ t))

lemma short_selected_nonneg (T Δ t : ℝ) :
    0≤((2*Real.pi:ℂ)⁻¹*InfiniteWeightedShortAFESpectral.sixth T Δ χ t).re := by
  have hc : (2*Real.pi:ℂ)⁻¹=(↑((2*Real.pi:ℝ)⁻¹):ℂ) := by push_cast;rfl
  rw [hc,InfiniteWeightedShortAFESpectral.sixth]
  simp only [mul_re,ofReal_re,ofReal_im,mul_zero,zero_mul,sub_zero]
  exact mul_nonneg (inv_nonneg.mpr (mul_nonneg (by norm_num) Real.pi_pos.le)) (mul_nonneg (AdmissibleShortTest.real_pos T Δ t).le
    (FrickeOrientedMoment.nonneg χ t))

/-- The exact full-density domination on t>0 implies the original LOW residual sign. -/
theorem low (hprim : χ.IsPrimitive) (hχ : χ^2≠1) (T : ℝ) (hT : 0<T)
    (hdom : ∀ t : ℝ,0<t→((2*Real.pi:ℂ)⁻¹*(InfiniteWeightedAFESpectral.sixth T χ t+
      InfiniteWeightedAFESpectral.sixth T χ (-t))).re≤(AllCuspInfiniteAFEDensity.low χ T t).re) :
    0≤(∫ t : ℝ,AllCuspInfiniteAFEResidual.lowDensity χ T t).re := by
  rw [AllCuspResidualHalfLineFold.low_integral χ hχ T hT hprim]
  have hi := (AllCuspResidualHalfLineFold.low_integrable χ hχ T hT hprim).integrableOn
    (s:=Ioi (0:ℝ))
  have he : (∫ t in Ioi (0:ℝ),AllCuspResidualHalfLineFold.low χ T t).re=
      ∫ t in Ioi (0:ℝ),(AllCuspResidualHalfLineFold.low χ T t).re := (integral_re hi).symm
  rw [he]
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  change 0≤(AllCuspInfiniteAFEDensity.low χ T t-
    (2*Real.pi:ℂ)⁻¹*(InfiniteWeightedAFESpectral.sixth T χ t+
      InfiniteWeightedAFESpectral.sixth T χ (-t))).re
  rw [sub_re]
  exact sub_nonneg.mpr (hdom t ht)

/-- The exact full-density domination on t>0 implies the original SHORT residual sign. -/
theorem short (hprim : χ.IsPrimitive) (hχ : χ^2≠1) (T Δ : ℝ) (hΔ : 1≤Δ) (hT : Δ^2≤T)
    (hdom : ∀ t : ℝ,0<t→((2*Real.pi:ℂ)⁻¹*(InfiniteWeightedShortAFESpectral.sixth T Δ χ t+
      InfiniteWeightedShortAFESpectral.sixth T Δ χ (-t))).re≤(AllCuspInfiniteAFEDensity.short χ T Δ t).re) :
    0≤(∫ t : ℝ,AllCuspInfiniteAFEResidual.shortDensity χ T Δ t).re := by
  rw [AllCuspResidualHalfLineFold.short_integral χ hχ T Δ hΔ hT hprim]
  have hi := (AllCuspResidualHalfLineFold.short_integrable χ hχ T Δ hΔ hT hprim).integrableOn
    (s:=Ioi (0:ℝ))
  have he : (∫ t in Ioi (0:ℝ),AllCuspResidualHalfLineFold.short χ T Δ t).re=
      ∫ t in Ioi (0:ℝ),(AllCuspResidualHalfLineFold.short χ T Δ t).re := (integral_re hi).symm
  rw [he]
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  change 0≤(AllCuspInfiniteAFEDensity.short χ T Δ t-
    (2*Real.pi:ℂ)⁻¹*(InfiniteWeightedShortAFESpectral.sixth T Δ χ t+
      InfiniteWeightedShortAFESpectral.sixth T Δ χ (-t))).re
  rw [sub_re]
  exact sub_nonneg.mpr (hdom t ht)

end DirichletWeylBound.AllCuspResidualDomination
