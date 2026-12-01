module

public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaOddEuclidean
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaRectangularVectorDecomposition
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaRectangularVectorPhase

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.TernaryThetaRectangularVectorPoisson
open UpperHalfPlane TernaryThetaEuclidean TernaryThetaRectangularVectorKernel TernaryThetaRectangularCosetArithmetic
open TernaryThetaPolar TernaryThetaCosetTranslation TernaryThetaRectangularVectorPhase TernaryThetaRectangularDiscriminant
open TernaryThetaOddSchwartz TernaryThetaFourierInversion
open TernaryThetaOddFinite (euclideanTest_vector)
open scoped FourierTransform RealInnerProductSpace

lemma vector_add (u v : Fin 3→ℝ) : vector (u+v)=vector u+vector v := rfl

/-- Change from Euclidean dual coordinates to the proved integral polar dual coordinates. -/
def dualSwap : (Fin 3→ℤ) ≃ (Fin 3→ℤ) where
  toFun v := ![v 0,v 2,v 1]
  invFun v := ![v 0,v 2,v 1]
  left_inv v := by funext i;fin_cases i <;> rfl
  right_inv v := by funext i;fin_cases i <;> rfl

lemma dualSwap_frequency (A N : ℕ) (v : Fin 3→ℤ) :
    vector ![(dualSwap v 0:ℝ)/(A:ℝ),(dualSwap v 1:ℝ),(dualSwap v 2:ℝ)/(N:ℝ)]=
      frequency (realParameter A N v) := by
  congr 1
  funext i
  fin_cases i <;> simp [realParameter_formula,dualSwap]
  ring

lemma phase_frequency (d t : Fin 3→ℝ) :
    MultidimensionalPoisson.phase (vector d) (frequency t)=e (polar d t) := by
  rw [MultidimensionalPoisson.phase_eq_exp,real_inner_comm,inner_frequency]
  unfold e
  congr 1
  push_cast
  ring

/-- Actual odd-Schwartz Poisson on the prescribed level lattice and genuine polar dual. -/
lemma gaussian_poisson (A N : ℕ) [NeZero A] [NeZero N] (z τ : ℍ) (d : Fin 3→ℝ) :
    (∑'w : Fin 3→ℤ,test z τ (d+![(A:ℝ)*(w 0:ℝ),(w 1:ℝ),(N:ℝ)*(w 2:ℝ)]))=
      ((A:ℂ)*(N:ℂ))⁻¹*(factor τ/star (τ:ℂ))*∑'v : Fin 3→ℤ,
        test z (inverted τ) (realParameter A N v)*e (polar d (realParameter A N v)) := by
  have h := TernaryThetaRectangularLattice.affine_poisson A N (TernaryThetaOddFinite.euclideanTest z τ) (vector d)
  simp_rw [←vector_add,euclideanTest_vector] at h
  rw [←dualSwap.tsum_eq (fun m : Fin 3→ℤ =>
    𝓕 (TernaryThetaOddFinite.euclideanTest z τ:Space→ℂ)
      (vector ![(m 0:ℝ)/(A:ℝ),(m 1:ℝ),(m 2:ℝ)/(N:ℝ)])*
    MultidimensionalPoisson.phase (vector d) (vector ![(m 0:ℝ)/(A:ℝ),(m 1:ℝ),(m 2:ℝ)/(N:ℝ)]))] at h
  simp_rw [dualSwap_frequency,TernaryThetaOddEuclidean.fourier_frequency,TernaryThetaOddFourier.transform_inverted,phase_frequency] at h
  rw [h]
  simp_rw [mul_assoc ((factor τ/star (τ:ℂ)))]
  rw [tsum_mul_left]
  ring

/-- Finite-discriminant odd-Schwartz Poisson, retaining the positive synthesis phase convention. -/
lemma raw_poisson (A N : ℕ) [NeZero A] [NeZero N] (r : Residues A N) (z τ : ℍ) :
    raw A N r z τ=((A:ℂ)*(N:ℂ))⁻¹*(factor τ/star (τ:ℂ))*∑s : Residues A N,sPhase A N r s*raw A N s z (inverted τ) := by
  have h := gaussian_poisson A N z τ (realParameter A N (representative A N r))
  simp_rw [←point_eq_shift] at h
  change raw A N r z τ=_ at h
  rw [h]
  congr 1
  simp_rw [sPhase_residue,mul_comm _ (sPhase A N r _)]
  exact TernaryThetaRectangularVectorDecomposition.sum_dual_cosets A N z (inverted τ) (sPhase A N r)

/-- Actual S-transformation of all genuine coset series. -/
lemma raw_S (A N : ℕ) [NeZero A] [NeZero N] (r : Residues A N) (z τ : ℍ) :
    raw A N r z (inverted τ)=((A:ℂ)*(N:ℂ))⁻¹*(factor (inverted τ)/star (inverted τ:ℂ))*∑s : Residues A N,sPhase A N r s*raw A N s z τ := by
  simpa only [inverted_involutive] using raw_poisson A N r z (inverted τ)

/-- Exact normalized S factor, with every determinant, height and principal square-root factor retained. -/
def normalizedSFactor (A N : ℕ) (τ : ℍ) : ℂ :=
  ((((inverted τ).im^(3/2:ℝ):ℝ):ℂ)/((τ.im^(3/2:ℝ):ℝ):ℂ))*((A:ℂ)*(N:ℂ))⁻¹*(factor (inverted τ)/star (inverted τ:ℂ))

lemma normalized_S (A N : ℕ) [NeZero A] [NeZero N] (r : Residues A N) (z τ : ℍ) :
    normalized A N r z (inverted τ)=normalizedSFactor A N τ*
      ∑s : Residues A N,sPhase A N r s*normalized A N s z τ := by
  have hv : ((τ.im^(3/2:ℝ):ℝ):ℂ)≠0 := Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos τ.im_pos (3/2)).ne'
  simp only [normalized,raw_S,normalizedSFactor]
  have he : (∑s : Residues A N,sPhase A N r s*(((τ.im^(3/2:ℝ):ℝ):ℂ)*raw A N s z τ))=
      ((τ.im^(3/2:ℝ):ℝ):ℂ)*∑s : Residues A N,sPhase A N r s*raw A N s z τ := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s _
    ring
  rw [he]
  field_simp

end DirichletWeylBound.TernaryThetaRectangularVectorPoisson
