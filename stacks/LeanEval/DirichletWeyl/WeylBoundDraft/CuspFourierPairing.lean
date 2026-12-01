module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CuspFourierPartition
public import LeanEval.DirichletWeyl.WeylBoundDraft.CuspFourierTensor
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalHyperbolicCoordinates
public import LeanEval.DirichletWeyl.WeylBoundDraft.HorizontalMeanLaplacianPairing

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.CuspFourierPairing
open Complex UpperHalfPlane MeasureTheory PoincareUnfolding
open CuspFourierPhase CuspFourierPartition CuspFourierTensor OriginalHyperbolicCoordinates
open HorizontalMeanPairing HorizontalMeanLaplacianPairing HorizontalSecondSeed
open scoped ComplexConjugate ContDiff

/-- The literal positive-phase conjugate Fourier coefficient used by the weak pairing. -/
def conjugateMode (n : ℤ) (F : ℍ → ℂ) (y : ℝ) : ℂ :=
  ∫ x in (0:ℝ)..1, phase n x * conj (F (ofComplex (⟨x,y⟩:ℂ)))

theorem coordinate_tensor (a η : ℝ → ℂ) (F : ℍ → ℂ) (x y : ℝ) (hy : 0 < y) :
    complexLift (fun z : ℍ => CuspFourierTensor.tensor a η z * conj (F z)) (⟨x,y⟩:ℂ) =
      a x * (weight η y * conj (F (ofComplex (⟨x,y⟩:ℂ)))) := by
  simp only [complexLift, CuspFourierTensor.tensor,
    ofComplex_apply_of_im_pos (show 0 < (⟨x,y⟩:ℂ).im from hy)]
  rw [Complex.real_smul]
  dsimp [weight]
  ring

/-- Genuine Fubini plus the original smooth partition extracts the weighted mode. -/
theorem fold_ae (a η : ℝ → ℂ) (n : ℤ) (c : ℂ) (F : ℍ → ℂ)
    (hF : ∀ y > (0:ℝ), Function.Periodic (fun x => F (ofComplex (⟨x,y⟩:ℂ))) 1)
    (ha : ∀ x ∈ Set.Ioo (0:ℝ) 1, a x + a (x+1) = c * phase n x)
    (hs : Function.support a ⊆ Set.Icc (0:ℝ) 2)
    (hi : Integrable (fun z : ℍ => CuspFourierTensor.tensor a η z * conj (F z))) :
    (fun y => ∫ x : ℝ, complexLift (fun z : ℍ => CuspFourierTensor.tensor a η z * conj (F z))
      (⟨x,y⟩:ℂ)) =ᵐ[volume.restrict (Set.Ioi (0:ℝ))]
      (fun y => c * (weight η y * conjugateMode n F y)) := by
  filter_upwards [(integrable_coordinates _ hi).prod_left_ae,
    ae_restrict_mem measurableSet_Ioi] with y hiy hy
  have he : (fun x : ℝ => complexLift (fun z : ℍ => CuspFourierTensor.tensor a η z * conj (F z))
      (⟨x,y⟩:ℂ)) = fun x => a x * (weight η y * conj (F (ofComplex (⟨x,y⟩:ℂ)))) := by
    funext x
    exact coordinate_tensor a η F x y hy
  rw [he] at hiy ⊢
  have hp : Function.Periodic (fun x => weight η y * conj (F (ofComplex (⟨x,y⟩:ℂ)))) 1 := by
    intro x
    change weight η y * conj (F (ofComplex (⟨x+1,y⟩:ℂ))) =
      weight η y * conj (F (ofComplex (⟨x,y⟩:ℂ)))
    exact congrArg (fun z : ℂ => weight η y * conj z) (hF y hy x)
  rw [twisted_full_fold a (phase n) _ c (periodic n) (phase_ne_zero n) hp ha hs hiy]
  congr 1
  unfold conjugateMode
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro x _
  ring

theorem integral_tensor (a η : ℝ → ℂ) (n : ℤ) (c : ℂ) (F : ℍ → ℂ)
    (hF : ∀ y > (0:ℝ), Function.Periodic (fun x => F (ofComplex (⟨x,y⟩:ℂ))) 1)
    (ha : ∀ x ∈ Set.Ioo (0:ℝ) 1, a x + a (x+1) = c * phase n x)
    (hs : Function.support a ⊆ Set.Icc (0:ℝ) 2)
    (hi : Integrable (fun z : ℍ => CuspFourierTensor.tensor a η z * conj (F z))) :
    (∫ z : ℍ, CuspFourierTensor.tensor a η z * conj (F z)) =
      c * ∫ y in Set.Ioi (0:ℝ), weight η y * conjugateMode n F y := by
  rw [integral_coordinates _ hi, integral_congr_ae (fold_ae a η n c F hF ha hs hi), integral_const_mul]

/-- All extracted vertical pairings are integrable, not merely assigned a default integral. -/
theorem integrable_weight_mode (η : ℝ → ℂ) (n : ℤ) (F : ℍ → ℂ)
    (hF : ∀ y > (0:ℝ), Function.Periodic (fun x => F (ofComplex (⟨x,y⟩:ℂ))) 1)
    (hi : Integrable (fun z : ℍ => CuspFourierTensor.tensor (amplitude n) η z * conj (F z))) :
    IntegrableOn (fun y => weight η y * conjugateMode n F y) (Set.Ioi (0:ℝ)) := by
  have he := fold_ae (amplitude n) η n 1 F hF
    (fun x hx => by simpa using amplitude_add_one n ⟨hx.1.le,hx.2.le⟩)
    ((subset_tsupport _).trans (support_amplitude n)) hi
  change Integrable (fun y => weight η y * conjugateMode n F y)
    (volume.restrict (Set.Ioi (0:ℝ)))
  simpa only [one_mul] using (integrable_coordinates _ hi).integral_prod_right.congr he

end DirichletWeylBound.CuspFourierPairing
