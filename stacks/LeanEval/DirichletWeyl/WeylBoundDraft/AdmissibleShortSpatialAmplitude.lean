module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortCoshAmplitude
public import LeanEval.DirichletWeyl.WeylBoundDraft.RescaledMinusJets
public import LeanEval.DirichletWeyl.WeylBoundDraft.TriplePhaseIntegral

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AdmissibleShortSpatialAmplitude
open Complex MeasureTheory Set CoupledPoissonWeight

/-- The positive clipping agrees with every point in the actual dyadic support. -/
def coordinate (i : Fin 3)(u : Space) : ℝ := RescaledMinusJets.coord i u
lemma coordinate_pos (i : Fin 3)(u : Space) : 0<coordinate i u := RescaledMinusJets.coord_pos i u
lemma coordinate_eq {u : Space}(hu : DyadicRescale.profile u≠0)(i : Fin 3) : coordinate i u=u i :=
  RescaledMinusJets.coord_eq hu i

def amplitude {q : ℕ}(χ : DirichletCharacter ℂ q)(T Δ Y₁ Y₂ u : ℝ)(y : Space) : ℂ :=
  (DyadicRescale.profile y:ℂ)*AdmissibleShortCoshAmplitude.amplitude χ T Δ
    (Y₁*coordinate 0 y) (Y₂*(coordinate 1 y*coordinate 2 y)) u

lemma amplitude_eq {q : ℕ}(χ : DirichletCharacter ℂ q)(T Δ Y₁ Y₂ v : ℝ)(u : Space) :
    amplitude χ T Δ Y₁ Y₂ v u=(DyadicRescale.profile u:ℂ)*
      AdmissibleShortCoshAmplitude.amplitude χ T Δ (Y₁*u 0) (Y₂*(u 1*u 2)) v := by
  by_cases hu : DyadicRescale.profile u=0
  · simp [amplitude,hu]
  · simp only [amplitude,coordinate_eq hu]

lemma support_subset {q : ℕ}(χ : DirichletCharacter ℂ q)(T Δ Y₁ Y₂ v : ℝ) :
    Function.support (amplitude χ T Δ Y₁ Y₂ v)⊆TriplePhaseIntegral.unitBox := by
  intro u hu
  have hp : DyadicRescale.profile u≠0 := by intro he;exact hu (by simp [amplitude,he])
  exact RescaledMinusJets.profile_support hp

end DirichletWeylBound.AdmissibleShortSpatialAmplitude
