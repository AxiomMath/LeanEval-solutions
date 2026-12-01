module

public import LeanEval.DirichletWeyl.WeylBoundDraft.RescaledFourierProfile
public import LeanEval.DirichletWeyl.WeylBoundDraft.CubicPhaseScaling
public import LeanEval.DirichletWeyl.WeylBoundDraft.NonoscillatoryParameters

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.PhysicalPhaseParameters
open Real RescaledFourierProfile

/-- The product of the actual four physical scales, including the modulus C/q. -/
theorem product_scales {q : ℕ} [NeZero q] (M : Fin 3 → ℝ) (C : ℝ) :
    (∏ i, physicalScales q M C i) = C*(∏ i, M i)/(q:ℝ) := by
  simp only [Fin.prod_univ_succAbove _ (Fin.last 3),physicalScales,
    Fin.lastCases_last,Fin.succAbove_last,Fin.lastCases_castSucc]
  ring

/-- All four common Mellin exponents give exactly the power of their scale product. -/
theorem product_scale_powers {q : ℕ} [NeZero q] {M : Fin 3 → ℝ} (hM : ∀ i, 0 < M i)
    {C : ℝ} (hC : 0 < C) (s : ℝ) :
    (∏ i, physicalScales q M C i^s) = (C*(∏ i, M i)/(q:ℝ))^s := by
  rw [← product_scales M C]
  exact Real.finsetProd_rpow _ _ (fun i _ => (physicalScales_pos hM hC i).le) s

/-- The conductor cancels from the literal cubic phase after physical dilation. -/
theorem normalized_phase {q : ℕ} [NeZero q] (M : Fin 3 → ℝ) {C : ℝ} (hC : C ≠ 0) (e : ℝ) :
    (2*π*e/(q:ℝ))*CubicPhaseScaling.ratioScale (physicalScales q M C) =
      2*π*e*((∏ i, M i)/C) := by
  have hq : (q:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  simp only [CubicPhaseScaling.ratioScale,physicalScales,Fin.prod_univ_three]
  change (2*π*e/(q:ℝ))*(M 0*M 1*M 2/(C/(q:ℝ))) = _
  field_simp

/-- The actual normalized Bessel scale and frequency scales have the exact cubic relation. -/
theorem frequency_product (k : DyadicSeries.Scale) (M : Fin 3 → ℝ) {C : ℝ} (hC : C ≠ 0) :
    (NormalizedMinusEstimate.argumentScale k C)^2*((∏ i, M i)/C) =
      ∏ i, frequencyScale k M C i := by
  rw [NormalizedMinusEstimate.argumentScale,div_pow,
    Real.sq_sqrt (NormalizedMinusEstimate.volumeScale_pos k).le]
  rw [show (∏ i, frequencyScale k M C i) =
      (∏ i, DyadicPoisson.scales k i)*(∏ i, M i)/C^3 from
    NonoscillatoryParameters.frequency_product C (DyadicPoisson.scales k) M]
  unfold NormalizedMinusEstimate.volumeScale
  simp only [Fin.prod_univ_three]
  field_simp

end DirichletWeylBound.PhysicalPhaseParameters
