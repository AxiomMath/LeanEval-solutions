module

public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaRectangularEvenDecomposition
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaRectangularVectorPoisson

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.TernaryThetaRectangularEvenPoisson
open UpperHalfPlane TernaryThetaEuclidean TernaryThetaRectangularEvenKernel
open TernaryThetaRectangularCosetArithmetic TernaryThetaRectangularDiscriminant
open TernaryThetaRectangularVectorKernel (realParameter point_eq_shift)
open TernaryThetaRectangularVectorPoisson (vector_add dualSwap dualSwap_frequency phase_frequency)
open TernaryThetaPolar TernaryThetaCosetTranslation TernaryThetaRectangularVectorPhase
open TernaryThetaFourierInversion
open scoped FourierTransform RealInnerProductSpace

/-- Genuine even Gaussian Poisson, with its own Fourier factor and the actual qR covolume. -/
lemma gaussian_poisson (A N : ℕ) [NeZero A] [NeZero N] (z τ : ℍ) (d : Fin 3→ℝ) :
    (∑'w : Fin 3→ℤ,TernaryThetaSchwartz.gaussian z τ
      (d+![(A:ℝ)*(w 0:ℝ),(w 1:ℝ),(N:ℝ)*(w 2:ℝ)]))=
      ((A:ℂ)*(N:ℂ))⁻¹*factor τ*∑'v : Fin 3→ℤ,
        TernaryThetaSchwartz.gaussian z (inverted τ) (realParameter A N v)*
          e (polar d (realParameter A N v)) := by
  have h := TernaryThetaRectangularLattice.affine_poisson A N (TernaryThetaEuclidean.gaussian z τ) (vector d)
  simp_rw [←vector_add,TernaryThetaRectangularEvenKernel.gaussian_vector] at h
  rw [←dualSwap.tsum_eq (fun m : Fin 3→ℤ =>
    𝓕 (TernaryThetaEuclidean.gaussian z τ:Space→ℂ)
      (vector ![(m 0:ℝ)/(A:ℝ),(m 1:ℝ),(m 2:ℝ)/(N:ℝ)])*
    MultidimensionalPoisson.phase (vector d) (vector ![(m 0:ℝ)/(A:ℝ),(m 1:ℝ),(m 2:ℝ)/(N:ℝ)]))] at h
  simp_rw [dualSwap_frequency,TernaryThetaEuclidean.fourier_frequency,
    transform_inverted,←TernaryThetaSchwartz.gaussian_apply,phase_frequency] at h
  rw [h]
  simp_rw [mul_assoc (factor τ)]
  rw [tsum_mul_left]
  ring

lemma raw_poisson (A N : ℕ) [NeZero A] [NeZero N] (r : Residues A N) (z τ : ℍ) :
    raw A N r z τ=((A:ℂ)*(N:ℂ))⁻¹*factor τ*
      ∑s : Residues A N,sPhase A N r s*raw A N s z (inverted τ) := by
  have h := gaussian_poisson A N z τ (realParameter A N (representative A N r))
  simp_rw [←point_eq_shift] at h
  change raw A N r z τ=_ at h
  rw [h]
  congr 1
  simp_rw [sPhase_residue,mul_comm _ (sPhase A N r _)]
  exact TernaryThetaRectangularEvenDecomposition.sum_dual_cosets A N z (inverted τ) (sPhase A N r)

lemma raw_S (A N : ℕ) [NeZero A] [NeZero N] (r : Residues A N) (z τ : ℍ) :
    raw A N r z (inverted τ)=((A:ℂ)*(N:ℂ))⁻¹*factor (inverted τ)*
      ∑s : Residues A N,sPhase A N r s*raw A N s z τ := by
  simpa only [inverted_involutive] using raw_poisson A N r z (inverted τ)

/-- Exact even factor: principal Fourier roots, even sqrt-height ratio and actual covolume. -/
def normalizedSFactor (A N : ℕ) (τ : ℍ) : ℂ :=
  ((Real.sqrt (inverted τ).im:ℂ)/(Real.sqrt τ.im:ℂ))*
    ((A:ℂ)*(N:ℂ))⁻¹*factor (inverted τ)

lemma normalized_S (A N : ℕ) [NeZero A] [NeZero N] (r : Residues A N) (z τ : ℍ) :
    normalized A N r z (inverted τ)=normalizedSFactor A N τ*
      ∑s : Residues A N,sPhase A N r s*normalized A N s z τ := by
  have hv : (Real.sqrt τ.im:ℂ)≠0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr τ.im_pos).ne'
  simp only [normalized,raw_S,normalizedSFactor]
  have he : (∑s : Residues A N,sPhase A N r s*((Real.sqrt τ.im:ℂ)*raw A N s z τ))=
      (Real.sqrt τ.im:ℂ)*∑s : Residues A N,sPhase A N r s*raw A N s z τ := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s _
    ring
  rw [he]
  field_simp

end DirichletWeylBound.TernaryThetaRectangularEvenPoisson
