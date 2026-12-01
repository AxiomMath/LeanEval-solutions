module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspQuadraticGaussianSynthesis
public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspRegularColumnGaussianLimit
public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspQuadraticGaussianConvergence
public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspCompactColumnIntegral

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AllCuspQuadraticCompactColumnSynthesis
open Classical Complex MeasureTheory Filter AllCuspLogPackets
open scoped Topology
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

/-- Exact compact angular synthesis by the genuine analytically filled columns, obtained from
actual Gaussian quotient-L2 convergence and the proved spectral approximate identity. -/
lemma extended_wave_ae (hχ : χ^2=1) (a : SingularCusp χ→CompactSmoothL2Tests.space) :
    (AllCuspQuadraticSchwartzSynthesis.wave χ (fun j=>AllCuspCompactFrequency.seed (a j)) : UpperHalfPlane→ℂ)
      =ᵐ[volume.restrict (HyperbolicQuotient.gamma0Domain q)]
        fun z=>∑ j : SingularCusp χ,(2*Real.pi:ℂ)⁻¹*(∫t : ℝ,(a j).val t*
          AllCuspExtendedColumn.column χ j z ((1/2:ℂ)+(t:ℂ)*Complex.I)) := by
  apply L2BoundaryIdentification.ae_eq _ _ _ _
    (AllCuspQuadraticGaussianConvergence.tendsto_wave χ hχ (fun j=>AllCuspCompactFrequency.seed (a j)))
    (fun n=>AllCuspQuadraticGaussianSynthesis.wave_ae χ (SchwartzGaussianConvergence.parameter_pos n) hχ a)
  intro z
  exact tendsto_finsetSum _ (fun j _=>(AllCuspRegularColumnGaussianLimit.tendsto_pairing χ j z (a j)).const_mul _)

/-- The original quotient-L2 compact-frequency wave is the literal original normalized-column
integral. Only a singleton is discarded when replacing the filled threshold value. -/
lemma wave_ae (hχ : χ^2=1) (a : SingularCusp χ→CompactSmoothL2Tests.space) :
    (AllCuspQuadraticSchwartzSynthesis.wave χ (fun j=>AllCuspCompactFrequency.seed (a j)) : UpperHalfPlane→ℂ)
      =ᵐ[volume.restrict (HyperbolicQuotient.gamma0Domain q)]
        fun z=>∑ j : SingularCusp χ,(2*Real.pi:ℂ)⁻¹*AllCuspColumnCompactIntegral.value χ j (a j) z := by
  apply (extended_wave_ae χ hχ a).trans
  filter_upwards [] with z
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  have hp (t : ℝ) : (1/2:ℂ)+(t:ℂ)*Complex.I=AllCuspColumnFunctionalEquation.point t := by
    unfold AllCuspColumnFunctionalEquation.point
    ring
  simp_rw [hp]
  exact AllCuspCompactColumnIntegral.extended_integral_eq χ j (a j) z

end DirichletWeylBound.AllCuspQuadraticCompactColumnSynthesis
