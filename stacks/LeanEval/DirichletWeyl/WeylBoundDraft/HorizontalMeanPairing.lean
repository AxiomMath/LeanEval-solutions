module

public import LeanEval.DirichletWeyl.WeylBoundDraft.HorizontalMeanSeed
public import LeanEval.DirichletWeyl.WeylBoundDraft.HorizontalMeanFold
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalHyperbolicCoordinates
public import LeanEval.DirichletWeyl.WeylBoundDraft.HorizontalSecondSeed

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.HorizontalMeanPairing
open Complex UpperHalfPlane MeasureTheory PoincareUnfolding
open HorizontalMeanPartition HorizontalMeanSeed HorizontalMeanFold OriginalHyperbolicCoordinates
open scoped ComplexConjugate

/-- The literal conjugate horizontal mean, at positive heights in the consumer. -/
def mean (F : ℍ → ℂ) (y : ℝ) : ℂ :=
  ∫ x in (0:ℝ)..1, conj (F (ofComplex (⟨x,y⟩:ℂ)))

/-- The actual hyperbolic weight of a vertical test. -/
def weight (η : ℝ → ℂ) (y : ℝ) : ℂ := (((1/y)^2 : ℝ) : ℂ) * η y

theorem coordinate_tensor (η : ℝ → ℂ) (F : ℍ → ℂ) (x y : ℝ) (hy : 0 < y) :
    complexLift (fun z : ℍ => tensor η z * conj (F z)) (⟨x,y⟩:ℂ) =
      (cutoff x : ℂ) * (weight η y * conj (F (ofComplex (⟨x,y⟩:ℂ)))) := by
  simp only [complexLift, tensor, ofComplex_apply_of_im_pos (show 0 < (⟨x,y⟩:ℂ).im from hy)]
  rw [Complex.real_smul]
  dsimp [weight]
  ring

/-- Exact extraction of the actual horizontal mean by the concrete original compact test.
Only genuine integrability and pointwise period-one behavior are used. -/
theorem integral_tensor (η : ℝ → ℂ) (F : ℍ → ℂ)
    (hF : ∀ y > (0:ℝ), Function.Periodic (fun x => F (ofComplex (⟨x,y⟩:ℂ))) 1)
    (hi : Integrable (fun z : ℍ => tensor η z * conj (F z))) :
    (∫ z : ℍ, tensor η z * conj (F z)) =
      ∫ y in Set.Ioi (0:ℝ), weight η y * mean F y := by
  rw [integral_coordinates _ hi]
  apply integral_congr_ae
  filter_upwards [(integrable_coordinates _ hi).prod_left_ae,
    ae_restrict_mem measurableSet_Ioi] with y hiy hy
  have he : (fun x : ℝ => complexLift (fun z : ℍ => tensor η z * conj (F z)) (⟨x,y⟩:ℂ)) =
      fun x => (cutoff x : ℂ) * (weight η y * conj (F (ofComplex (⟨x,y⟩:ℂ)))) := by
    funext x
    exact coordinate_tensor η F x y hy
  rw [he] at hiy ⊢
  have hp : Function.Periodic (fun x => weight η y * conj (F (ofComplex (⟨x,y⟩:ℂ)))) 1 := by
    intro x
    exact congrArg (fun v : ℂ => weight η y * conj v) (hF y hy x)
  rw [full_cutoff_fold _ hp hiy, intervalIntegral.integral_const_mul]
  rfl

theorem coordinate_secondTensor (η : ℝ → ℂ) (F : ℍ → ℂ) (x y : ℝ) (hy : 0 < y) :
    complexLift (fun z : ℍ => HorizontalSecondSeed.tensor η z * conj (F z)) (⟨x,y⟩:ℂ) =
      ((deriv (deriv cutoff) x : ℝ) : ℂ) *
        (weight η y * conj (F (ofComplex (⟨x,y⟩:ℂ)))) := by
  simp only [complexLift, HorizontalSecondSeed.tensor,
    ofComplex_apply_of_im_pos (show 0 < (⟨x,y⟩:ℂ).im from hy)]
  rw [Complex.real_smul]
  dsimp [weight]
  ring

/-- The entire horizontal second-derivative contribution vanishes after genuine Fubini. -/
theorem integral_secondTensor (η : ℝ → ℂ) (F : ℍ → ℂ)
    (hF : ∀ y > (0:ℝ), Function.Periodic (fun x => F (ofComplex (⟨x,y⟩:ℂ))) 1)
    (hi : Integrable (fun z : ℍ => HorizontalSecondSeed.tensor η z * conj (F z))) :
    (∫ z : ℍ, HorizontalSecondSeed.tensor η z * conj (F z)) = 0 := by
  rw [integral_coordinates _ hi]
  have he : (fun y => ∫ x : ℝ,
      complexLift (fun z : ℍ => HorizontalSecondSeed.tensor η z * conj (F z)) (⟨x,y⟩:ℂ))
      =ᵐ[volume.restrict (Set.Ioi (0:ℝ))] 0 := by
    filter_upwards [(integrable_coordinates _ hi).prod_left_ae,
      ae_restrict_mem measurableSet_Ioi] with y hiy hy
    have he : (fun x : ℝ => complexLift (fun z : ℍ => HorizontalSecondSeed.tensor η z * conj (F z)) (⟨x,y⟩:ℂ)) =
        fun x => ((deriv (deriv cutoff) x : ℝ) : ℂ) *
          (weight η y * conj (F (ofComplex (⟨x,y⟩:ℂ)))) := by
      funext x
      exact coordinate_secondTensor η F x y hy
    rw [he] at hiy ⊢
    have hp : Function.Periodic (fun x => weight η y * conj (F (ofComplex (⟨x,y⟩:ℂ)))) 1 := by
      intro x
      exact congrArg (fun v : ℂ => weight η y * conj v) (hF y hy x)
    exact full_second_fold _ hp hiy
  rw [integral_congr_ae he]
  exact integral_zero _ _

end DirichletWeylBound.HorizontalMeanPairing
