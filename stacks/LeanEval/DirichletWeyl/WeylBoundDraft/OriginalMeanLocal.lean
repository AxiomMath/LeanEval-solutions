module

public import LeanEval.DirichletWeyl.WeylBoundDraft.HorizontalMeanPairing
public import LeanEval.DirichletWeyl.WeylBoundDraft.CuspMeanTests
public import Mathlib.MeasureTheory.Function.LocallyIntegrable

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OriginalMeanLocal
open Complex UpperHalfPlane MeasureTheory CompactQuotientL2 CuspScaling
open HorizontalMeanPairing CuspidalZeroMode
open scoped ComplexConjugate Topology ENNReal
variable {q : ℕ} [NeZero q]

/-- The literal interval mean is the conjugate of the original cusp-slice mean. -/
theorem mean_eq (χ : DirichletCharacter ℂ q) (f : DomainL2 q)
    (σ : KloostermanCosets.SL2) (y : ℝ) :
    mean (fun z => representative χ f (scaling q σ • z)) y =
      conj (∫ x in Set.Ico (0:ℝ) 1,
        CuspTailEnergy.slice (q := q) (representative χ f) σ y x) := by
  change (∫ x in (0:ℝ)..1, conj (CuspTailEnergy.slice (q := q)
    (representative χ f) σ y x)) = _
  rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1),
    integral_conj, integral_Ico_eq_integral_Ioc]

/-- Local quotient L² gives actual integrability of the literal mean on every positive band. -/
theorem integrableOn_band (χ : DirichletCharacter ℂ q) (f : DomainL2 q)
    (σ : KloostermanCosets.SL2) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntegrableOn (mean (fun z => representative χ f (scaling q σ • z))) (Set.Icc a b) := by
  have hi : Integrable (fun p => CuspBandRestriction.restriction χ σ ha hab f p)
      ((volume.restrict (Set.Ico (0:ℝ) 1)).prod (volume.restrict (Set.Icc a b))) :=
    MemLp.integrable (by norm_num : (1:ℝ≥0∞) ≤ 2) (Lp.memLp _)
  have hm := hi.integral_prod_right.congr (CuspMeanTests.means_ae χ f σ ha hab)
  exact (Complex.conjCLE.toContinuousLinearMap.integrable_comp hm).congr (Filter.Eventually.of_forall fun y => (mean_eq χ f σ y).symm)

/-- Genuine local integrability at all positive heights, without a smoothness assumption. -/
theorem locallyIntegrableOn (χ : DirichletCharacter ℂ q) (f : DomainL2 q)
    (σ : KloostermanCosets.SL2) :
    LocallyIntegrableOn (mean (fun z => representative χ f (scaling q σ • z))) (Set.Ioi 0) := by
  intro y hy
  refine ⟨Set.Icc (y/2) (y+1), ?_, integrableOn_band χ f σ (by change 0 < y at hy; linarith)
    (by change 0 < y at hy; linarith)⟩
  exact nhdsWithin_le_nhds (Icc_mem_nhds (by change 0 < y at hy; linarith) (by linarith))

end DirichletWeylBound.OriginalMeanLocal
