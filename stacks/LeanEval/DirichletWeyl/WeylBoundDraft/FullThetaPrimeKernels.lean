module

public import LeanEval.DirichletWeyl.WeylBoundDraft.FullThetaPrimeTests
public import LeanEval.DirichletWeyl.WeylBoundDraft.FullThetaPrimeMultiplicity
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaAffineProjectedKernels

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.FullThetaPrimeKernels
open UpperHalfPlane TernaryThetaAffineCoordinates TernaryThetaRectangularDiscriminant
open TernaryThetaAffineSourceDual TernaryThetaAffineSourceSpace TernaryThetaSelectedDilation
open FullThetaPrimeFiber TernaryThetaSchwartz TernaryThetaOddSchwartz

lemma sum_mul (N : ℕ) (c : ℂ) (f : (Fin 3→ℤ)→ℂ) :
    sum N (fun v=>c*f v)=c • sum N f := by
  funext r
  exact tsum_mul_left

lemma project_sum_mul (N : ℕ) [NeZero N] (c : ℂ) (f : (Fin 3→ℤ)→ℂ)
    (r : Residues (width N) (period N)) :
    project N (sum N (fun v=>c*f v)) r=c*project N (sum N f) r := by
  rw [sum_mul,map_smul]
  rfl

variable (N : ℕ) [NeZero N]

def evenRaw (r : Residues (width N) (period N)) (z τ : ℍ) : ℂ :=
  project N (sum N (fun v=>gaussian z τ (parameter N v))) r

def oddRaw (r : Residues (width N) (period N)) (z τ : ℍ) : ℂ :=
  project N (sum N (fun v=>test z τ (parameter N v))) r

lemma even_normalized (r : Residues (width N) (period N)) (z τ : ℍ) :
    TernaryThetaAffineProjectedKernels.even N r z τ=(Real.sqrt τ.im:ℂ)*evenRaw N r z τ := by
  unfold TernaryThetaAffineProjectedKernels.even TernaryThetaRectangularEvenKernel.normalized
  simp_rw [←FullThetaPrimeTests.even_raw]
  change project N ((Real.sqrt τ.im:ℂ) • sum N (fun v=>gaussian z τ (parameter N v))) r=_
  rw [map_smul]
  rfl

lemma odd_normalized (r : Residues (width N) (period N)) (z τ : ℍ) :
    TernaryThetaAffineProjectedKernels.odd N r z τ=((τ.im^(3/2:ℝ):ℝ):ℂ)*oddRaw N r z τ := by
  unfold TernaryThetaAffineProjectedKernels.odd TernaryThetaRectangularVectorKernel.normalized
  simp_rw [←FullThetaPrimeTests.odd_raw]
  change project N (((τ.im^(3/2:ℝ):ℝ):ℂ) • sum N (fun v=>test z τ (parameter N v))) r=_
  rw [map_smul]
  rfl

variable (p : ℕ) [Fact p.Prime]

def evenTwistRaw (r : Residues (width N) (period N)) (z τ : ℍ) : ℂ :=
  project N (sum N (fun v=>FullThetaPrimeMultiplicity.character p N v*gaussian z τ (parameter N v))) r

def oddTwistRaw (r : Residues (width N) (period N)) (z τ : ℍ) : ℂ :=
  project N (sum N (fun v=>FullThetaPrimeMultiplicity.character p N v*test z τ (parameter N v))) r

def evenTwist (r : Residues (width N) (period N)) (z τ : ℍ) : ℂ :=
  (Real.sqrt τ.im:ℂ)*evenTwistRaw N p r z τ

def oddTwist (r : Residues (width N) (period N)) (z τ : ℍ) : ℂ :=
  ((τ.im^(3/2:ℝ):ℝ):ℂ)*oddTwistRaw N p r z τ

end DirichletWeylBound.FullThetaPrimeKernels
