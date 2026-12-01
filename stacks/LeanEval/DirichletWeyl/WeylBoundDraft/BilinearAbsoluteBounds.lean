module
public import LeanEval.DirichletWeyl.WeylBoundDraft.ClosedSubspaceParseval
public import Mathlib.MeasureTheory.Function.L2Space

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.BilinearAbsoluteBounds
open Complex MeasureTheory
open scoped ComplexConjugate

/-- Absolute cross-coefficient mass of a genuine closed-subspace Hilbert basis. -/
lemma cusp {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (S : ClosedSubmodule ℂ E) {ι : Type*} (b : HilbertBasis ι ℂ S) (F G : E) :
    (∑'i,‖ClosedSubspaceParseval.coefficient S b F i*
      conj (ClosedSubspaceParseval.coefficient S b G i)‖)≤‖F‖*‖G‖ := by
  have hpq : (2:ENNReal).toReal.HolderConjugate (2:ENNReal).toReal := by
    simpa only [ENNReal.toReal_ofNat] using Real.HolderConjugate.two_two
  have H := lp.tsum_mul_le_mul_norm' hpq
    (b.repr (ClosedSubspaceParseval.project S F)) (b.repr (ClosedSubspaceParseval.project S G))
  have hp (x:E) : ‖ClosedSubspaceParseval.project S x‖≤‖x‖ :=
    S.toSubmodule.norm_orthogonalProjectionOnto_apply_le x
  simp only [LinearIsometryEquiv.norm_map,HilbertBasis.repr_apply_apply] at H
  simpa only [norm_mul,norm_conj,ClosedSubspaceParseval.coefficient_eq] using
    H.trans (mul_le_mul (hp F) (hp G) (norm_nonneg _) (norm_nonneg _))

/-- Square integrability gives the L2 norm-function without requiring any chosen representative. -/
lemma memLp_norm {α : Type*} [MeasurableSpace α] {μ : Measure α} (f : α→ℂ)
    (hf : Integrable (fun a => ‖f a‖^2) μ) : MemLp (fun a => ‖f a‖) 2 μ := by
  have hm : AEStronglyMeasurable (fun a => ‖f a‖) μ := by
    simpa only [Real.sqrt_sq (norm_nonneg _)] using Real.continuous_sqrt.comp_aestronglyMeasurable hf.aestronglyMeasurable
  exact (memLp_two_iff_integrable_sq hm).mpr hf

/-- Cauchy--Schwarz for the literal complex cross density, with exact square masses. -/
lemma integral_norm_inner {α : Type*} [MeasurableSpace α] {μ : Measure α} (f g : α→ℂ)
    (hf : Integrable (fun a => ‖f a‖^2) μ) (hg : Integrable (fun a => ‖g a‖^2) μ) :
    (∫a,‖inner ℂ (g a) (f a)‖ ∂μ)≤
      Real.sqrt (∫a,‖f a‖^2 ∂μ)*Real.sqrt (∫a,‖g a‖^2 ∂μ) := by
  have H := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (Filter.Eventually.of_forall (fun a => norm_nonneg (f a)))
    (Filter.Eventually.of_forall (fun a => norm_nonneg (g a)))
    (by simpa only [ENNReal.ofReal_ofNat] using memLp_norm f hf)
    (by simpa only [ENNReal.ofReal_ofNat] using memLp_norm g hg)
  simpa only [RCLike.inner_apply,norm_mul,norm_conj,Real.rpow_two,←Real.sqrt_eq_rpow] using H

end DirichletWeylBound.BilinearAbsoluteBounds
