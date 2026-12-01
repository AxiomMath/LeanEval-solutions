module

public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaOddCosetArithmetic
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaOddFinite
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaOddLattice

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.TernaryThetaOddVectorKernel
open UpperHalfPlane TernaryTraceZero TernaryThetaOddDual TernaryThetaOddDiscriminant
open TernaryThetaOddCosetArithmetic TernaryThetaOddFinite TernaryThetaOddSchwartz
open TernaryThetaEuclidean TernaryThetaOddLattice

/-- Actual rational polar-dual coordinates of the auxiliary lattice, embedded in the reals. -/
def realParameter (N : ℕ) (v : Fin 3 → ℤ) : Fin 3 → ℝ := fun i => (parameter N v i:ℝ)

lemma realParameter_formula (N : ℕ) (v : Fin 3 → ℤ) :
    realParameter N v=![(v 0:ℝ)/6,(v 1:ℝ)/(N:ℝ),(v 2:ℝ)] := by
  funext i
  fin_cases i <;> simp [realParameter,parameter]

def point (N : ℕ) (r : Residues N) (w : Fin 3 → ℤ) : Fin 3 → ℝ :=
  realParameter N (representative N r+scale N w)

lemma point_eq_shift (N : ℕ) [NeZero N] (r : Residues N) (w : Fin 3 → ℤ) :
    point N r w=realParameter N (representative N r)+![3*(w 0:ℝ),(w 1:ℝ),(N:ℝ)*(w 2:ℝ)] := by
  unfold point realParameter
  rw [parameter_add,parameter_scale]
  funext i
  fin_cases i <;> simp [TernaryThetaOddDual.embed]

lemma quadratic_realParameter (N : ℕ) (v : Fin 3 → ℤ) :
    quadratic (realParameter N v)=((quadratic (parameter N v):ℚ):ℝ) := by
  simp [quadratic,realParameter]

/-- The genuine odd Schwartz summand on every actual discriminant coset. -/
def term (N : ℕ) (r : Residues N) (z τ : ℍ) (w : Fin 3 → ℤ) : ℂ := test z τ (point N r w)

lemma term_euclidean (N : ℕ) [NeZero N] (r : Residues N) (z τ : ℍ) (w : Fin 3 → ℤ) :
    term N r z τ w=euclideanTest z τ
      (vector (realParameter N (representative N r))+vector ![3*(w 0:ℝ),(w 1:ℝ),(N:ℝ)*(w 2:ℝ)]) := by
  rw [term,point_eq_shift,←euclideanTest_vector]
  rfl

lemma summable (N : ℕ) [NeZero N] (r : Residues N) (z τ : ℍ) : Summable (term N r z τ) := by
  have h := (integerEquiv N).summable_iff.mpr
    (LatticePoisson.summable_periodisation (TernaryThetaOddLattice.lattice N) (euclideanTest z τ)
      (vector (realParameter N (representative N r))))
  simp only [Function.comp_def,integerEquiv_coe] at h
  exact h.congr (fun w => (term_euclidean N r z τ w).symm)

/-- The actual absolutely convergent 18N²-component odd theta kernel. -/
def raw (N : ℕ) (r : Residues N) (z τ : ℍ) : ℂ := ∑'w,term N r z τ w

/-- Conventional negative-half-weight normalization. -/
def normalized (N : ℕ) (r : Residues N) (z τ : ℍ) : ℂ := (τ.im^(3/2:ℝ):ℝ)*raw N r z τ

end DirichletWeylBound.TernaryThetaOddVectorKernel
