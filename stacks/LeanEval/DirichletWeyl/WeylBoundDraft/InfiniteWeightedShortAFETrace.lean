module

public import LeanEval.DirichletWeyl.WeylBoundDraft.InfiniteWeightedShortAFESpectral
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalBilinearExhaustion

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.InfiniteWeightedShortAFETrace
open Complex MeasureTheory Filter CubicAFEIndex OriginalCubicSpectralBasis OriginalWeightedShortAFETrace
open InfiniteWeightedShortAFEConvergence InfiniteWeightedShortAFESpectral
open scoped Topology
variable (T Δ : ℝ) (hΔ : 1≤Δ) (hT : Δ^2≤T) {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

/-- Genuine full weighted NEWshort trace: original geometry equals the full central cubic series,
selected sixth integral with dt/(2pi), and the retained actual complex residual. -/
theorem identity (B : Basis χ) (hprimitive : χ.IsPrimitive) (hχ : χ^2≠1) :
    (∑'p,geometry T Δ χ p)=(∑'k,cuspMoment T Δ χ B k)+
      (2*Real.pi)⁻¹ • (∫t:ℝ,sixth T Δ χ t)+(∑'p,residual T Δ hΔ hT χ hχ p) := by
  have H := InfiniteWeightedShortAFEConvergence.identity T Δ hΔ hT χ B hχ
  simp_rw [cusp_sum T Δ hΔ hT χ B hprimitive] at H
  rw [integral_congr_ae (density_sum_ae T Δ hΔ hT χ hprimitive hχ)] at H
  exact H

/-- The true infinite arithmetic series at any fixed localization is the literal finite moment. -/
lemma localized_sum (B : Basis χ) (hprimitive : χ.IsPrimitive) (hχ : χ^2≠1)
    (L : ℝ) (hL : 0≤L) (A Z : ℝ) :
    (∑'p,coefficient p*(FiniteSpectralCutoffTrace.cusp B L hL (rightVector T Δ hΔ hT χ p) (leftVector T Δ hΔ hT χ p)+
      FiniteSpectralCutoffTrace.continuous χ hχ A Z (rightVector T Δ hΔ hT χ p) (leftVector T Δ hΔ hT χ p)))=
      OriginalFiniteFrickeMoment.moment B L hL (fun lam => (OriginalShortSpectralWeight.weight T Δ lam:ℂ))
        A Z (fun t=>AdmissibleShortTest.test T Δ (t:ℂ)) := by
  have hp (p:EisensteinAFE.CubicIndex q) : coefficient p*(FiniteSpectralCutoffTrace.cusp B L hL
      (rightVector T Δ hΔ hT χ p) (leftVector T Δ hΔ hT χ p)+FiniteSpectralCutoffTrace.continuous χ hχ A Z
      (rightVector T Δ hΔ hT χ p) (leftVector T Δ hΔ hT χ p))=4*WeightedShortAFEArithmeticLimit.term T Δ B L hL A Z p := by
    rw [coefficient,div_mul_eq_mul_div,mul_div_assoc,WeightedShortAFECutoffTrace.localized_eq T Δ hΔ hT B hχ]
  simp_rw [hp]
  exact (WeightedShortAFEArithmeticLimit.hasSum_four T Δ B hprimitive (fun h=>hχ (by rw [h,one_pow])) L hL A Z).tsum_eq

include hΔ hT in
/-- Actual finite cusp and compact continuous moments exhaust their full convergent spectral expression,
with the infinite arithmetic exchange justified by the concrete NEWshort norm criterion. -/
theorem tendsto_moment (B : Basis χ) (hprimitive : χ.IsPrimitive) (hχ : χ^2≠1) :
    Tendsto (fun N:ℕ=>OriginalFiniteFrickeMoment.moment B N (Nat.cast_nonneg N)
      (fun lam => (OriginalShortSpectralWeight.weight T Δ lam:ℂ)) (-N) N (fun t=>AdmissibleShortTest.test T Δ (t:ℂ)))
      atTop (𝓝 ((∑'k,cuspMoment T Δ χ B k)+(2*Real.pi)⁻¹ • (∫t:ℝ,sixth T Δ χ t))) := by
  have H := OriginalBilinearExhaustion.tendsto_trace coefficient (rightVector T Δ hΔ hT χ) (leftVector T Δ hΔ hT χ)
    (norm_criterion T Δ hΔ hT χ) B hχ
  simp_rw [localized_sum T Δ hΔ hT χ B hprimitive hχ,geometry_eq T Δ hΔ hT χ,residual_eq T Δ hΔ hT χ] at H
  rw [(summable_geometry T Δ hΔ hT χ).of_norm.tsum_sub (summable_residual T Δ hΔ hT χ B hχ).of_norm,
    identity T Δ hΔ hT χ B hprimitive hχ,add_sub_cancel_right] at H
  exact H

end DirichletWeylBound.InfiniteWeightedShortAFETrace
