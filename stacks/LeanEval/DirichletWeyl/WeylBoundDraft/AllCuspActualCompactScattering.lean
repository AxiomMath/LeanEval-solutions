module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspCompactColumnSynthesis
public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspCompactReflectionIntegral
public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspNormPreservingResidual

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AllCuspActualCompactScattering
open Classical Complex MeasureTheory AllCuspLogPackets
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

lemma negative_seeds (g : SingularCusp χ→StrictPositiveSmoothL2.space) :
    AllCuspCompactWaveDefect.negativeSeeds χ g=
      fun j=>AllCuspCompactFrequency.seed (CompactFrequencyReflection.reflect (g j).val) := by
  funext j
  exact (CompactFrequencyReflection.seed_reflect (g j).val).symm

/-- Genuine original negative compact waves have exactly the reflected literal column integral. -/
lemma negative_wave_ae (hχ : χ^2≠1) (g : SingularCusp χ→StrictPositiveSmoothL2.space) :
    (AllCuspCompactWaveDefect.negativeWave χ g : UpperHalfPlane→ℂ)
      =ᵐ[volume.restrict (HyperbolicQuotient.gamma0Domain q)]
        fun z=>∑ j : SingularCusp χ,(2*Real.pi:ℂ)⁻¹*AllCuspColumnCompactIntegral.value χ j
          (CompactFrequencyReflection.reflect (g j).val) z := by
  unfold AllCuspCompactWaveDefect.negativeWave
  rw [negative_seeds]
  exact AllCuspCompactColumnSynthesis.wave_ae χ hχ _

/-- Actual compact negative synthesis equals the literal scattered positive synthesis in the
original quotient L2. All column realization and Gaussian limits are proved inputs. -/
lemma wave_eq (hχ : χ^2≠1) (g : SingularCusp χ→StrictPositiveSmoothL2.space) :
    AllCuspCompactWaveDefect.negativeWave χ g=
      AllCuspCompactFrequency.wave χ
        (AllCuspStrictPositiveData.positive χ (AllCuspStrictPositiveData.scattered χ g)) := by
  apply Lp.ext
  have hp := AllCuspCompactColumnSynthesis.wave_ae χ hχ
    (fun j=>(AllCuspStrictPositiveData.scattered χ g j).val)
  filter_upwards [negative_wave_ae χ hχ g,hp] with z hn hp
  exact hn.trans ((AllCuspCompactReflectionIntegral.sum_scattered χ hχ g z).trans hp.symm)

/-- Unconditional full-cusp scattering unitarity and vanishing of the original negative Schwartz
residual, obtained from the actual wave identity. The original signed residual is retained. -/
lemma matrix_and_residual (hχ : χ^2≠1) :
    (∀ t : ℝ,AllCuspBoundaryMatrix.matrix χ t*AllCuspBoundaryMatrix.matrix χ (-t)=1) ∧
    (∀ (h : SingularCusp χ→SchwartzMap ℝ ℂ) (_hh : ∀ j,AllCuspNegativeSchwartz.Negative (h j)),
      AllCuspNegativeProjection.residual χ hχ h=0) :=
  AllCuspNormPreservingResidual.matrix_and_residual_of_strict_compact_wave_eq χ hχ (wave_eq χ hχ)

end DirichletWeylBound.AllCuspActualCompactScattering
