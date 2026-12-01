module

public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaOddLattice
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaOddEuclidean
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaOddVectorDecomposition
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaOddVectorPhase

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.TernaryThetaOddVectorPoisson
open UpperHalfPlane TernaryThetaEuclidean TernaryThetaOddVectorKernel TernaryThetaOddCosetArithmetic
open TernaryThetaPolar TernaryThetaCosetTranslation TernaryThetaOddVectorPhase TernaryThetaOddDiscriminant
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

lemma dualSwap_frequency (N : ℕ) (v : Fin 3→ℤ) :
    vector ![(dualSwap v 0:ℝ)/3,(dualSwap v 1:ℝ),(dualSwap v 2:ℝ)/(N:ℝ)]=
      frequency (realParameter N v) := by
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
lemma gaussian_poisson (N : ℕ) [NeZero N] (z τ : ℍ) (d : Fin 3→ℝ) :
    (∑'w : Fin 3→ℤ,test z τ (d+![3*(w 0:ℝ),(w 1:ℝ),(N:ℝ)*(w 2:ℝ)]))=
      (3*(N:ℂ))⁻¹*(factor τ/star (τ:ℂ))*∑'v : Fin 3→ℤ,
        test z (inverted τ) (realParameter N v)*e (polar d (realParameter N v)) := by
  have h := TernaryThetaOddLattice.affine_poisson N (TernaryThetaOddFinite.euclideanTest z τ) (vector d)
  simp_rw [←vector_add,euclideanTest_vector] at h
  rw [←dualSwap.tsum_eq (fun m : Fin 3→ℤ =>
    𝓕 (TernaryThetaOddFinite.euclideanTest z τ:Space→ℂ)
      (vector ![(m 0:ℝ)/3,(m 1:ℝ),(m 2:ℝ)/(N:ℝ)])*
    MultidimensionalPoisson.phase (vector d) (vector ![(m 0:ℝ)/3,(m 1:ℝ),(m 2:ℝ)/(N:ℝ)]))] at h
  simp_rw [dualSwap_frequency,TernaryThetaOddEuclidean.fourier_frequency,TernaryThetaOddFourier.transform_inverted,phase_frequency] at h
  rw [h]
  simp_rw [mul_assoc ((factor τ/star (τ:ℂ)))]
  rw [tsum_mul_left]
  ring

/-- Finite-discriminant odd-Schwartz Poisson, retaining the positive synthesis phase convention. -/
lemma raw_poisson (N : ℕ) [NeZero N] (r : Residues N) (z τ : ℍ) :
    raw N r z τ=(3*(N:ℂ))⁻¹*(factor τ/star (τ:ℂ))*∑s : Residues N,sPhase N r s*raw N s z (inverted τ) := by
  have h := gaussian_poisson N z τ (realParameter N (representative N r))
  simp_rw [←point_eq_shift] at h
  change raw N r z τ=_ at h
  rw [h]
  congr 1
  simp_rw [sPhase_residue,mul_comm _ (sPhase N r _)]
  exact TernaryThetaOddVectorDecomposition.sum_dual_cosets N z (inverted τ) (sPhase N r)

/-- Actual S-transformation of all genuine coset series. -/
lemma raw_S (N : ℕ) [NeZero N] (r : Residues N) (z τ : ℍ) :
    raw N r z (inverted τ)=(3*(N:ℂ))⁻¹*(factor (inverted τ)/star (inverted τ:ℂ))*∑s : Residues N,sPhase N r s*raw N s z τ := by
  simpa only [inverted_involutive] using raw_poisson N r z (inverted τ)

/-- Exact normalized S factor, with every determinant, height and principal square-root factor retained. -/
def normalizedSFactor (N : ℕ) (τ : ℍ) : ℂ :=
  ((((inverted τ).im^(3/2:ℝ):ℝ):ℂ)/((τ.im^(3/2:ℝ):ℝ):ℂ))*(3*(N:ℂ))⁻¹*(factor (inverted τ)/star (inverted τ:ℂ))

lemma normalized_S (N : ℕ) [NeZero N] (r : Residues N) (z τ : ℍ) :
    normalized N r z (inverted τ)=normalizedSFactor N τ*
      ∑s : Residues N,sPhase N r s*normalized N s z τ := by
  have hv : ((τ.im^(3/2:ℝ):ℝ):ℂ)≠0 := Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos τ.im_pos (3/2)).ne'
  simp only [normalized,raw_S,normalizedSFactor]
  have he : (∑s : Residues N,sPhase N r s*(((τ.im^(3/2:ℝ):ℝ):ℂ)*raw N s z τ))=
      ((τ.im^(3/2:ℝ):ℝ):ℂ)*∑s : Residues N,sPhase N r s*raw N s z τ := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s _
    ring
  rw [he]
  field_simp

end DirichletWeylBound.TernaryThetaOddVectorPoisson
