module

public import LeanEval.DirichletWeyl.WeylBoundDraft.InfiniteWeightedAFESpectral
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalBilinearExhaustion

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.InfiniteWeightedAFETrace
open Complex MeasureTheory Filter CubicAFEIndex OriginalCubicSpectralBasis OriginalWeightedAFETrace
open InfiniteWeightedAFEConvergence InfiniteWeightedAFESpectral
open scoped Topology
variable (T : ℝ) (hT : 0<T) {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

/-- Genuine full weighted LOW trace: original geometry equals the full central cubic series,
selected sixth integral with dt/(2pi), and the retained actual complex residual. -/
theorem identity (B : Basis χ) (hprimitive : χ.IsPrimitive) (hχ : χ^2≠1) :
    (∑'p,geometry T χ p)=(∑'k,cuspMoment T χ B k)+
      (2*Real.pi)⁻¹ • (∫t:ℝ,sixth T χ t)+(∑'p,residual T hT χ hχ p) := by
  have H := InfiniteWeightedAFEConvergence.identity T hT χ B hχ
  simp_rw [cusp_sum T hT χ B hprimitive] at H
  rw [integral_congr_ae (density_sum_ae T hT χ hprimitive hχ)] at H
  exact H

/-- The true infinite arithmetic series at any fixed localization is the literal finite moment. -/
lemma localized_sum (B : Basis χ) (hprimitive : χ.IsPrimitive) (hχ : χ^2≠1)
    (L : ℝ) (hL : 0≤L) (A Z : ℝ) :
    (∑'p,coefficient p*(FiniteSpectralCutoffTrace.cusp B L hL (rightVector T hT χ p) (leftVector T hT χ p)+
      FiniteSpectralCutoffTrace.continuous χ hχ A Z (rightVector T hT χ p) (leftVector T hT χ p)))=
      OriginalFiniteFrickeMoment.moment B L hL (fun lam => (OriginalLowSpectralWeight.weight T lam:ℂ))
        A Z (fun t=>SpectralTest.lowTest T (t:ℂ)) := by
  have hp (p:EisensteinAFE.CubicIndex q) : coefficient p*(FiniteSpectralCutoffTrace.cusp B L hL
      (rightVector T hT χ p) (leftVector T hT χ p)+FiniteSpectralCutoffTrace.continuous χ hχ A Z
      (rightVector T hT χ p) (leftVector T hT χ p))=4*WeightedAFEArithmeticLimit.term T B L hL A Z p := by
    rw [coefficient,div_mul_eq_mul_div,mul_div_assoc,WeightedAFECutoffTrace.localized_eq T hT B hχ]
  simp_rw [hp]
  exact (WeightedAFEArithmeticLimit.hasSum_four T B hprimitive (fun h=>hχ (by rw [h,one_pow])) L hL A Z).tsum_eq

include hT in
/-- Actual finite cusp and compact continuous moments exhaust their full convergent spectral expression,
with the infinite arithmetic exchange justified by the concrete LOW norm criterion. -/
theorem tendsto_moment (B : Basis χ) (hprimitive : χ.IsPrimitive) (hχ : χ^2≠1) :
    Tendsto (fun N:ℕ=>OriginalFiniteFrickeMoment.moment B N (Nat.cast_nonneg N)
      (fun lam => (OriginalLowSpectralWeight.weight T lam:ℂ)) (-N) N (fun t=>SpectralTest.lowTest T (t:ℂ)))
      atTop (𝓝 ((∑'k,cuspMoment T χ B k)+(2*Real.pi)⁻¹ • (∫t:ℝ,sixth T χ t))) := by
  have H := OriginalBilinearExhaustion.tendsto_trace coefficient (rightVector T hT χ) (leftVector T hT χ)
    (norm_criterion T hT χ) B hχ
  simp_rw [localized_sum T hT χ B hprimitive hχ,geometry_eq T hT χ,residual_eq T hT χ] at H
  rw [(summable_geometry T hT χ).of_norm.tsum_sub (summable_residual T hT χ B hχ).of_norm,
    identity T hT χ B hprimitive hχ,add_sub_cancel_right] at H
  exact H

end DirichletWeylBound.InfiniteWeightedAFETrace
