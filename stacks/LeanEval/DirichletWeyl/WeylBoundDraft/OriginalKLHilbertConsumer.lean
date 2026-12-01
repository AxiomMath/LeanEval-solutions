module

public import LeanEval.DirichletWeyl.WeylBoundDraft.KLHilbertCompactAPI
public import LeanEval.DirichletWeyl.WeylBoundDraft.PoincareKLSeed

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OriginalKLHilbertConsumer
open Complex Set MeasureTheory PositiveWeightedL2Core KLHilbertMeasures KLHilbertIsometry

/-- The original Poincare seed's forward transform is literally the KL Hilbert integral. -/
theorem forward_eq (f : ℝ → ℂ) (t : ℝ) :
    PoincareKLSeed.forward f t = KLHilbertCompactAPI.forwardIntegral f t := by
  unfold PoincareKLSeed.forward KLHilbertCompactAPI.forwardIntegral
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  ring

/-- The actual original forward transform of each compact seed represents the adjoint. -/
theorem adjoint_ae (f : PositiveComplexL2Tests.space) :
    (forward (toLp spatial (KLHilbertCompactAPI.ofAmbient f)) : Positive → ℂ) =ᵐ[spectral]
      fun t => PoincareKLSeed.forward f.val t := by
  simpa only [forward_eq] using KLHilbertCompactAPI.forward_compact f

/-- Original compact spatial seeds obey the exact weighted KL Bessel inequality. -/
theorem bessel (f : PositiveComplexL2Tests.space) :
    (2 / Real.pi ^ 2) * (∫ t : ℝ in Ioi 0,
      ‖PoincareKLSeed.forward f.val t‖ ^ 2 * t * Real.sinh (Real.pi * t)) ≤
        ∫ x : ℝ in Ioi 0, ‖f.val x‖ ^ 2 / x := by
  simpa only [forward_eq] using KLHilbertCompactAPI.bessel_compact f

/-- The finite positive support interface used by the original Poincare series needs no extra
Hilbert or spectral hypotheses. -/
theorem bessel_ofBounds (f : ℝ → ℂ) (hf : Continuous f) {a b : ℝ} (ha : 0 < a)
    (hs : Function.support f ⊆ Icc a b) :
    (2 / Real.pi ^ 2) * (∫ t : ℝ in Ioi 0,
      ‖PoincareKLSeed.forward f t‖ ^ 2 * t * Real.sinh (Real.pi * t)) ≤
        ∫ x : ℝ in Ioi 0, ‖f x‖ ^ 2 / x :=
  bessel (PositiveComplexL2Tests.ofBounds f hf ha hs)

end DirichletWeylBound.OriginalKLHilbertConsumer
