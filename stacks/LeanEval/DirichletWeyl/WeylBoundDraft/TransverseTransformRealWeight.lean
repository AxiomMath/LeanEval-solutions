module

public import LeanEval.DirichletWeyl.WeylBoundDraft.UniformLogProfileCompactMultiplier
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortTransverseTransform

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory
namespace DirichletWeylBound.TransverseTransformRealWeight
open ProductMellin AdmissibleShortTransverseTransform

/-- Exact real-contour transfer for the genuine transverse F. The modulus-square
factor in the actual density occurs once on each side. -/
lemma transform {P : Type*} (F : UniformLogProfileFamily P)
    (S : Set (Fin 4 → ℝ)) (hS : IsCompact S) (p : P) (ρ : S)
    {q : ℕ} (χ : DirichletCharacter ℂ q) (j l m : ℕ) (κ η : ℝ → ℂ) (amp : ℂ)
    (phase c σ s T Δ b u r₁ r₂ : ℝ) (a : Fin 3 → ℝ) (t : Space 4) (y : ℝ) :
    AdmissibleShortTransverseTransform.transform χ j l m
      ((UniformLogProfileCompactMultiplier.realWeight F S hS).value (p,ρ)) κ η amp
      phase c σ s T Δ b u r₁ r₂ a (verticalLine 0 t) y=
    AdmissibleShortTransverseTransform.transform χ j l m (F.value p) κ η amp
      phase c σ s T Δ b u r₁ r₂ a (verticalLine ρ t) y := by
  unfold AdmissibleShortTransverseTransform.transform
  congr 1
  rw [CompactLogMellin.transform_verticalLine,CompactLogMellin.transform_verticalLine]
  apply congrArg (fun g : Space 4 → ℂ => (FourierTransform.fourier g : Space 4 → ℂ) ((2*Real.pi)⁻¹ • t))
  funext z
  simp only [CompactLogMellin.weighted,density,UniformLogProfileCompactMultiplier.realWeight_value,
    Pi.zero_apply,zero_mul,Finset.sum_const_zero,neg_zero,Real.exp_zero,one_smul,Complex.real_smul]
  ring

end DirichletWeylBound.TransverseTransformRealWeight
