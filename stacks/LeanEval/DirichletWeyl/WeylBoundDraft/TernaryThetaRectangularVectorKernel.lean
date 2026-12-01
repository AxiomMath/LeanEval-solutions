module

public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaRectangularCosetArithmetic
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaOddFinite
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaRectangularLattice

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.TernaryThetaRectangularVectorKernel
open UpperHalfPlane TernaryTraceZero TernaryThetaRectangularDual TernaryThetaRectangularDiscriminant
open TernaryThetaRectangularCosetArithmetic TernaryThetaOddFinite TernaryThetaOddSchwartz
open TernaryThetaEuclidean TernaryThetaRectangularLattice

/-- Actual rational polar-dual coordinates of the auxiliary lattice, embedded in the reals. -/
def realParameter (M N : ℕ) (v : Fin 3 → ℤ) : Fin 3 → ℝ := fun i => (parameter M N v i:ℝ)

lemma realParameter_formula (M N : ℕ) (v : Fin 3 → ℤ) :
    realParameter M N v=![(v 0:ℝ)/(2*(M:ℝ)),(v 1:ℝ)/(N:ℝ),(v 2:ℝ)] := by
  funext i
  fin_cases i <;> simp [realParameter,parameter]

def point (M N : ℕ) (r : Residues M N) (w : Fin 3 → ℤ) : Fin 3 → ℝ :=
  realParameter M N (representative M N r+scale M N w)

lemma point_eq_shift (M N : ℕ) [NeZero M] [NeZero N] (r : Residues M N) (w : Fin 3 → ℤ) :
    point M N r w=realParameter M N (representative M N r)+![(M:ℝ)*(w 0:ℝ),(w 1:ℝ),(N:ℝ)*(w 2:ℝ)] := by
  unfold point realParameter
  rw [parameter_add,parameter_scale]
  funext i
  fin_cases i <;> simp [TernaryThetaRectangularDual.embed]

lemma quadratic_realParameter (M N : ℕ) (v : Fin 3 → ℤ) :
    quadratic (realParameter M N v)=((quadratic (parameter M N v):ℚ):ℝ) := by
  simp [quadratic,realParameter]

/-- The genuine odd Schwartz summand on every actual discriminant coset. -/
def term (M N : ℕ) (r : Residues M N) (z τ : ℍ) (w : Fin 3 → ℤ) : ℂ := test z τ (point M N r w)

lemma term_euclidean (M N : ℕ) [NeZero M] [NeZero N] (r : Residues M N) (z τ : ℍ) (w : Fin 3 → ℤ) :
    term M N r z τ w=euclideanTest z τ
      (vector (realParameter M N (representative M N r))+vector ![(M:ℝ)*(w 0:ℝ),(w 1:ℝ),(N:ℝ)*(w 2:ℝ)]) := by
  rw [term,point_eq_shift,←euclideanTest_vector]
  rfl

lemma summable (M N : ℕ) [NeZero M] [NeZero N] (r : Residues M N) (z τ : ℍ) : Summable (term M N r z τ) := by
  have h := (integerEquiv M N).summable_iff.mpr
    (LatticePoisson.summable_periodisation (TernaryThetaRectangularLattice.lattice M N) (euclideanTest z τ)
      (vector (realParameter M N (representative M N r))))
  simp only [Function.comp_def,integerEquiv_coe] at h
  exact h.congr (fun w => (term_euclidean M N r z τ w).symm)

/-- The actual absolutely convergent 2M²N²-component odd theta kernel. -/
def raw (M N : ℕ) (r : Residues M N) (z τ : ℍ) : ℂ := ∑'w,term M N r z τ w

/-- Conventional negative-half-weight normalization. -/
def normalized (M N : ℕ) (r : Residues M N) (z τ : ℍ) : ℂ := (τ.im^(3/2:ℝ):ℝ)*raw M N r z τ

end DirichletWeylBound.TernaryThetaRectangularVectorKernel
