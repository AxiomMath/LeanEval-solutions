module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CarrierRetainedCoreF

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory
namespace DirichletWeylBound.CarrierRetainedCoreFEntire
open AdmissibleShortTransverseGeometry AdmissibleShortHGaussianNormalized

/-- Coordinate holomorphy of the literal selected core follows from its actual compact
Mellin density, including the original scalar multiplier and both carrier signs. -/
lemma differentiable_update {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {T Δ d D : ℝ} (hT : 0<T) (hΔ : 1≤Δ) (hDT : Δ^2≤T) (hd : 0<d)
    (M : ℕ) (v : DyadicTailSummation.Index) (e : HOctantPoisson.Signs)
    (k : PhysicalProfileDyadic.Index 4) (σ b : ℝ) (hb : |b|≤T)
    (z : Fin 4→ℂ) (y : ℝ) (j : Fin 4) :
    Differentiable ℂ (fun w=>CarrierSelectedCoreF.value χ T Δ M v e k σ b
      AdmissibleShortRetainedHCompact.cutoff d D (Function.update z j w) y) := by
  have hX := center_pos q v.2 _ (PhysicalProfileDyadic.scales_pos k)
  apply AdmissibleShortTransverseTransform.differentiable_update χ 0 0 0
    (BroadUniformLogProfile.family.smooth _) (BroadUniformLogProfile.family.compact_value _)
    (CarrierCoreScalarCutoff.smooth AdmissibleShortRetainedHCompact.smooth d D _)
    (AdmissibleShortRetainedHCompact.compact.mul_right) _ _ _ (by norm_num) hΔ (by nlinarith) hb
  exact div_pos (pow_pos (mul_pos hd (div_pos hT hX)) 2) (pow_pos (Real.cosh_pos _) 2)

end DirichletWeylBound.CarrierRetainedCoreFEntire
