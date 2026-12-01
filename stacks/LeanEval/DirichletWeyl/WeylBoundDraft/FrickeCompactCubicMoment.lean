module

public import LeanEval.DirichletWeyl.WeylBoundDraft.EisensteinCompactMajorant
public import LeanEval.DirichletWeyl.WeylBoundDraft.EisensteinCompactContinuity
public import LeanEval.DirichletWeyl.WeylBoundDraft.FrickeOrientedMoment

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.FrickeCompactCubicMoment
open Complex MeasureTheory Set EisensteinAFE
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
variable (A B : ℝ) (W : ℝ → ℂ) (hW : ContinuousOn W (Icc A B))
include hW

/-- Actual regularized density times the test is continuous on the compact integration set. -/
lemma continuous_multiplier : ContinuousOn (fun t => W t*(ActualFrickeDensity.regularDensity χ t:ℂ))
    (Icc A B) := hW.mul (continuous_ofReal.comp (ActualFrickeDensity.continuous_regular χ)).continuousOn

/-- The actual compact moment integrand is integrable through its continuous a.e. representative. -/
lemma integrable_moment :
    IntegrableOn (fun t => W t*(FrickeOrientedMoment.naturalSixth χ t:ℂ)) (Icc A B) := by
  have hcont := (ActualFrickeDensity.continuous_regular χ).mul
    (Submission.AnalyticBasics.continuous_sixth_power (χ⁻¹))
  have h := ContinuousOn.integrableOn_compact (μ:=volume) isCompact_Icc
    (hW.mul (continuous_ofReal.comp hcont).continuousOn)
  apply h.congr
  filter_upwards [ae_restrict_of_ae (ActualFrickeDensity.regular_eq_ae χ)] with t ht
  simp only [Pi.mul_apply,Function.comp_apply,FrickeOrientedMoment.naturalSixth,CompletedKernel.centralPoint,ht]

/-- The true uniform four-index majorant controls the absolute integrals of the actual raw density. -/
theorem summable_integral_norm :
    Summable (fun p : CubicIndex q => ∫t in Icc A B,
      ‖W t*(ActualFrickeDensity.actualDensity χ t:ℂ)*cubicTerm χ (-t) p‖) := by
  obtain ⟨M,hM,hMn,hb⟩ := EisensteinCompactMajorant.exists_cubic_majorant χ (|A|+|B|) (by positivity)
  have hf (p : CubicIndex q) : ContinuousOn (fun t : ℝ => cubicTerm χ (-t) p) (Icc A B) :=
    ((EisensteinCompactContinuity.continuous_cubic χ p).comp continuous_neg).continuousOn
  have hbound (p : CubicIndex q) (t : ℝ) (ht : t∈Icc A B) : ‖cubicTerm χ (-t) p‖≤M p := by
    apply hb (-t) _ p
    rw [abs_neg]
    exact abs_le.mpr ⟨by linarith [neg_abs_le A,abs_nonneg B,ht.1],by linarith [le_abs_self B,abs_nonneg A,ht.2]⟩
  have h := CompactWeightedSeries.summable_integral_norm _ M hM hMn A B hf hbound _
    (continuous_multiplier χ A B W hW)
  apply h.congr
  intro p
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae (ActualFrickeDensity.regular_eq_ae χ)] with t ht
  rw [ht]

/-- Individual actual cubic density terms are integrable, including the quadratic central point. -/
lemma integrable_term (p : CubicIndex q) :
    IntegrableOn (fun t => W t*(ActualFrickeDensity.actualDensity χ t:ℂ)*cubicTerm χ (-t) p) (Icc A B) := by
  have h := ContinuousOn.integrableOn_compact (μ:=volume) isCompact_Icc
    ((continuous_multiplier χ A B W hW).mul
      ((EisensteinCompactContinuity.continuous_cubic χ p).comp continuous_neg).continuousOn)
  apply h.congr
  filter_upwards [ae_restrict_of_ae (ActualFrickeDensity.regular_eq_ae χ)] with t ht
  simp only [Pi.mul_apply,Function.comp_apply,ht]

/-- Full absolute convergence justifies the original four-index integral-sum interchange. -/
theorem hasSum_integral :
    HasSum (fun p : CubicIndex q => ∫t in Icc A B,
      W t*(ActualFrickeDensity.actualDensity χ t:ℂ)*cubicTerm χ (-t) p)
      (∫t in Icc A B,W t*(ActualFrickeDensity.actualDensity χ t:ℂ)*∑'p : CubicIndex q,cubicTerm χ (-t) p) := by
  have h := hasSum_integral_of_summable_integral_norm
    (integrable_term χ A B W hW) (summable_integral_norm χ A B W hW)
  simpa only [tsum_mul_left] using h

/-- The compact selected Fricke sixth moment is exactly four times the full absolutely
convergent cubic-term integral series, in the actual inverse-character orientation. -/
theorem integral_eq_four_tsum (hχ : χ.IsPrimitive) (hne : χ≠1) :
    (∫t in Icc A B,W t*(FrickeOrientedMoment.naturalSixth χ t:ℂ))=
      4*∑'p : CubicIndex q,∫t in Icc A B,
        W t*(ActualFrickeDensity.actualDensity χ t:ℂ)*cubicTerm χ (-t) p := by
  rw [(hasSum_integral χ A B W hW).tsum_eq,← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Icc
  intro t ht
  dsimp only
  rw [tsum_cubicTerm χ hχ hne (-t),FrickeOrientedMoment.naturalSixth_eq_reflected]
  push_cast
  ring

/-- The same true identity in the original d,n1,n2,n3 order, with the literal AFE factors. -/
theorem integral_eq_four_series (hχ : χ.IsPrimitive) (hne : χ≠1) :
    (∫t in Icc A B,W t*(FrickeOrientedMoment.naturalSixth χ t:ℂ))=
      4*∑'d : {d : ℕ+ // d.val.Coprime q},∑'n1 : ℕ+,∑'n2 : ℕ+,∑'n3 : ℕ+,
        ∫t in Icc A B,W t*(ActualFrickeDensity.actualDensity χ t:ℂ)*
          (EisensteinHecke.coefficient q χ (-t) n1.val*
            EisensteinHecke.coefficient q χ (-t) (n2.val*n3.val)/
            ((d.val.val:ℂ)*(Real.sqrt ((n1.val*n2.val*n3.val:ℕ):ℝ):ℂ))*
            GL2AFEWeight.weight χ 1 (-t) (n1.val/q)*
            GL2AFEWeight.weight χ 2 (-t) (((d.val.val^2*n2.val*n3.val:ℕ):ℝ)/(q:ℝ)^2)) := by
  have hs := (hasSum_integral χ A B W hW).summable
  rw [integral_eq_four_tsum χ A B W hW hχ hne,hs.tsum_prod]
  simp_rw [(hs.prod_factor _).tsum_prod,((hs.prod_factor _).prod_factor _).tsum_prod,cubicTerm_eq]

end DirichletWeylBound.FrickeCompactCubicMoment
