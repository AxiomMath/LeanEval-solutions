module

public import LeanEval.DirichletWeyl.WeylBoundDraft.QuadraticWeightedShortPositiveInterchange
public import LeanEval.DirichletWeyl.WeylBoundDraft.QuadraticPositiveParseval

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.QuadraticWeightedShortPositiveTrace
open Complex MeasureTheory Set CubicAFEIndex OriginalWeightedShortAFETrace OriginalReflectionParity OriginalCubicSpectralBasis
open InfiniteWeightedShortAFEConvergence
variable (T Δ : ℝ) (hΔ : 1≤Δ) (hT : Δ^2≤T) {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ^2=1)

/-- The actual original residual of the genuine weighted even pair, including the literal AFE coefficient. -/
def residual (p : EisensteinAFE.CubicIndex q) : ℂ := coefficient p*
  inner ℂ (QuadraticPositiveParseval.residual χ hχ (evenPart χ (leftVector T Δ hΔ hT χ p)))
    (QuadraticPositiveParseval.residual χ hχ (evenPart χ (rightVector T Δ hΔ hT χ p)))

lemma residual_norm_sum (B : Basis χ) : Summable (fun p => ‖residual T Δ hΔ hT χ hχ p‖) := by
  apply (norm_criterion T Δ hΔ hT χ).of_nonneg_of_le (fun _ => norm_nonneg _)
  intro p
  simpa only [residual,norm_mul,mul_assoc] using mul_le_mul_of_nonneg_left
    (QuadraticPositiveParseval.even_residual_bound χ hχ B (rightVector T Δ hΔ hT χ p) (leftVector T Δ hΔ hT χ p))
    (norm_nonneg (coefficient p))

/-- Literal original weighted geometry equals cusp spectrum plus positive selected density plus residual. -/
lemma term_identity (B : Basis χ) (p : EisensteinAFE.CubicIndex q) :
    geometry T Δ χ p=(∑'k,cusp T Δ hΔ hT χ B p k)+
      (2*Real.pi)⁻¹ • (∫t in Ioi (0:ℝ),QuadraticWeightedShortAFEInterchange.density T Δ hΔ hT χ p t)+
      residual T Δ hΔ hT χ hχ p := by
  rw [←InfiniteWeightedShortAFEConvergence.geometry_eq T Δ hΔ hT χ p,OriginalBilinearInterchange.geometry,
    QuadraticPositiveParseval.even_identity χ hχ B]
  simp only [cusp,OriginalBilinearInterchange.cusp,QuadraticWeightedShortAFEInterchange.density,
    residual,tsum_mul_left,integral_const_mul,Complex.real_smul]
  ring

/-- Actual infinite quadratic weighted trace: all index exchanges are justified by proved norm summability. -/
theorem identity (B : Basis χ) :
    (∑'p,geometry T Δ χ p)=(∑'k,∑'p,cusp T Δ hΔ hT χ B p k)+
      (2*Real.pi)⁻¹ • (∫t in Ioi (0:ℝ),∑'p,QuadraticWeightedShortAFEInterchange.density T Δ hΔ hT χ p t)+
      (∑'p,residual T Δ hΔ hT χ hχ p) := by
  have hc := OriginalBilinearInterchange.cusp_outer coefficient (rightVector T Δ hΔ hT χ) (leftVector T Δ hΔ hT χ)
    (norm_criterion T Δ hΔ hT χ) B
  change Summable (fun p => ‖∑'k,cusp T Δ hΔ hT χ B p k‖) at hc
  have hi := QuadraticWeightedShortPositiveInterchange.density_integral_sum T Δ hΔ hT χ hχ
  have hr := residual_norm_sum T Δ hΔ hT χ hχ B
  have he : (∑'p,∑'k,cusp T Δ hΔ hT χ B p k)=∑'k,∑'p,cusp T Δ hΔ hT χ B p k :=
    OriginalBilinearInterchange.cusp_exchange coefficient (rightVector T Δ hΔ hT χ) (leftVector T Δ hΔ hT χ)
      (norm_criterion T Δ hΔ hT χ) B
  simp_rw [term_identity T Δ hΔ hT χ hχ B]
  rw [(hc.of_norm.add (hi.of_norm.const_smul _)).tsum_add hr.of_norm,
    hc.of_norm.tsum_add (hi.of_norm.const_smul _),hi.of_norm.tsum_const_smul _,he,
    QuadraticWeightedShortPositiveInterchange.density_exchange T Δ hΔ hT χ hχ]

/-- The full primitive nonprincipal quadratic sixth density, with the true original complex residual retained. -/
theorem sixth_identity (B : Basis χ) (hprimitive : χ.IsPrimitive) (hne : χ≠1) :
    (∑'p,geometry T Δ χ p)=(∑'k,InfiniteWeightedShortAFESpectral.cuspMoment T Δ χ B k)+
      (2*Real.pi)⁻¹ • (∫t in Ioi (0:ℝ),InfiniteWeightedShortAFESpectral.sixth T Δ χ t)+
      (∑'p,residual T Δ hΔ hT χ hχ p) := by
  rw [identity T Δ hΔ hT χ hχ B]
  simp_rw [InfiniteWeightedShortAFESpectral.cusp_sum T Δ hΔ hT χ B hprimitive]
  have he : (∫t in Ioi (0:ℝ),∑'p,QuadraticWeightedShortAFEInterchange.density T Δ hΔ hT χ p t)=
      ∫t in Ioi (0:ℝ),InfiniteWeightedShortAFESpectral.sixth T Δ χ t :=
    integral_congr_ae ((QuadraticWeightedShortAFESpectral.density_sum_ae T Δ hΔ hT χ hprimitive hχ hne).filter_mono
      (ae_mono Measure.restrict_le_self))
  rw [he]

end DirichletWeylBound.QuadraticWeightedShortPositiveTrace
