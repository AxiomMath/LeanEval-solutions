module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspGaussianPrimitiveSummability
public import LeanEval.DirichletWeyl.WeylBoundDraft.SchwartzGaussianMultiplier

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AllCuspGaussianPhysicalWave
open Classical Complex MeasureTheory AllCuspLogPackets
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

lemma summable_term (j : SingularCusp χ) (a : ℝ) (ha : 0<a) (g : SchwartzMap ℝ ℂ)
    (z : UpperHalfPlane) :
    Summable (fun n : BinaryLatticeGCD.Primitive=>
      ‖AllCuspSchwartzPrimitiveWave.term χ j (SchwartzGaussianMultiplier.smooth a ha g) z n‖) := by
  obtain ⟨C,hC,hc⟩ := SchwartzGaussianMultiplier.exponential_bound a ha g (3/2)
  exact AllCuspGaussianPrimitiveSummability.summable_term χ j _ hC (fun u=>by convert hc u using 1 <;> ring) z

/-- The actual Gaussian-smoothed original quotient-L2 wave equals its literal primitive-height
series, without an assumed summability or wave-identification premise. -/
lemma wave_ae (hχ : χ^2≠1) (a : ℝ) (ha : 0<a) (g : SingularCusp χ→SchwartzMap ℝ ℂ) :
    (AllCuspSchwartzSynthesis.wave χ (fun j=>SchwartzGaussianMultiplier.smooth a ha (g j)) : UpperHalfPlane→ℂ)
      =ᵐ[volume.restrict (HyperbolicQuotient.gamma0Domain q)]
        fun z=>∑ j : SingularCusp χ,AllCuspSchwartzPrimitiveWave.value χ j
          (SchwartzGaussianMultiplier.smooth a ha (g j)) z :=
  AllCuspSchwartzPrimitiveWave.wave_ae χ hχ _ (fun j z=>summable_term χ j a ha (g j) z)

end DirichletWeylBound.AllCuspGaussianPhysicalWave
