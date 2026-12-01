module

public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaOddCosets
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaOddEuclidean

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.TernaryThetaOddPoisson
open UpperHalfPlane TernaryThetaOddFinite TernaryThetaOddCosets TernaryThetaEuclidean
open TernaryThetaOddLattice TernaryThetaOddSchwartz TernaryThetaFourierInversion
open scoped FourierTransform RealInnerProductSpace

lemma coset_periodization (N : ℕ) [NeZero N] (r : ZMod 3) (z τ : ℍ) :
    (∑'v : TernaryThetaOddLattice.lattice N,euclideanTest z τ (offset r+(v:Space)))=coset N r z τ := by
  rw [←(integerEquiv N).tsum_eq]
  simp_rw [integerEquiv_coe]
  rfl

/-- Actual polar dual frequencies of the auxiliary index-three lattice. -/
def dualpoint (N : ℕ) (m : Fin 3 → ℤ) : Fin 3 → ℝ := ![(m 0:ℝ)/6,(m 2:ℝ)/(N:ℝ),(m 1:ℝ)]

lemma dual_frequency (N : ℕ) (m : Fin 3 → ℤ) :
    vector ![(m 0:ℝ)/3,(m 1:ℝ),(m 2:ℝ)/(N:ℝ)]=frequency (dualpoint N m) := by
  ext i
  fin_cases i <;> simp [vector,frequency,dualpoint]
  ring

/-- The finite Fourier coefficient is kept literal until its auxiliary-prime evaluation. -/
def finiteFactor (N : ℕ) (m : Fin 3 → ℤ) : ℂ :=
  ∑r : ZMod 3,(sign r:ℂ)*MultidimensionalPoisson.phase (offset r) (frequency (dualpoint N m))

lemma finiteFactor_formula (N : ℕ) (m : Fin 3 → ℤ) : finiteFactor N m=
    ∑r : ZMod 3,(sign r:ℂ)*Complex.exp (2*Real.pi*Complex.I*((r.val:ℝ)*(m 0:ℝ)/3)) := by
  unfold finiteFactor
  apply Finset.sum_congr rfl
  intro r hr
  rw [MultidimensionalPoisson.phase_eq_exp]
  congr 2
  simp [offset,frequency,dualpoint,vector,PiLp.inner_apply,Fin.sum_univ_three,RCLike.inner_apply]
  ring

/-- Exact target Fourier transformation of the concrete auxiliary finite-vector theta series. -/
lemma raw_poisson (N : ℕ) [NeZero N] (z τ : ℍ) :
    TernaryThetaOddFinite.raw N z τ=((3*(N:ℂ))⁻¹*(factor τ/star (τ:ℂ)))*
      ∑'m : Fin 3 → ℤ,test z (inverted τ) (dualpoint N m)*finiteFactor N m := by
  have h := MultidimensionalPoisson.finite_offset_poisson (TernaryThetaOddLattice.lattice N)
    (euclideanTest z τ) (fun r : ZMod 3 => (sign r:ℂ)) offset
  simp_rw [coset_periodization] at h
  rw [←raw_cosets,covolume] at h
  rw [←(dualIntegerEquiv N).tsum_eq] at h
  simp_rw [dualIntegerEquiv_coe,dual_frequency,TernaryThetaOddEuclidean.fourier_inverted] at h
  simp only [Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_ofNat] at h
  rw [h]
  change (3*(N:ℂ))⁻¹*(∑'m : Fin 3 → ℤ,
    ((factor τ/star (τ:ℂ))*test z (inverted τ) (dualpoint N m))*finiteFactor N m)=_
  simp_rw [mul_assoc]
  rw [tsum_mul_left]

end DirichletWeylBound.TernaryThetaOddPoisson
