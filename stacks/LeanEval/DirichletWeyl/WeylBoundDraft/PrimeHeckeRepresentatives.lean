module
public import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine
public import Mathlib.Algebra.Field.ZMod

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.PrimeHeckeRepresentatives
open Matrix Matrix.SpecialLinearGroup OnePoint
open scoped MatrixGroups
abbrev SL2 := SL(2,ℤ)
abbrev Mat2 := Matrix (Fin 2) (Fin 2) ℤ
abbrev Index (p : ℕ) := OnePoint (ZMod p)

/-- The literal p+1 determinant-p representatives: translation/dilation and the infinity branch. -/
def matrix (p : ℕ) (i : Index p) : Mat2 :=
  i.elim !![(p:ℤ),0;0,1] (fun b => !![1,(b.val:ℤ);0,(p:ℤ)])

/-- Explicit integral adjugates, with no rational matrix choices. -/
def adjoint (p : ℕ) (i : Index p) : Mat2 :=
  i.elim !![1,0;0,(p:ℤ)] (fun b => !![(p:ℤ),-(b.val:ℤ);0,1])

lemma det_matrix (p : ℕ) (i : Index p) : (matrix p i).det=(p:ℤ) := by
  induction i using OnePoint.rec <;> simp [matrix,Matrix.det_fin_two_of]

lemma adjoint_mul (p : ℕ) (i : Index p) : adjoint p i*matrix p i=(p:ℤ) • (1 : Mat2) := by
  induction i using OnePoint.rec <;> ext j k <;> fin_cases j <;> fin_cases k <;>
    simp [matrix,adjoint,Matrix.mul_apply,Fin.sum_univ_two,mul_comm]

lemma matrix_adjoint (p : ℕ) (i : Index p) : matrix p i*adjoint p i=(p:ℤ) • (1 : Mat2) := by
  induction i using OnePoint.rec <;> ext j k <;> fin_cases j <;> fin_cases k <;>
    simp [matrix,adjoint,Matrix.mul_apply,Fin.sum_univ_two]

/-- The transpose-flip encodes the right-coset action on finite slopes. -/
def flip (g : SL2) : SL2 := ⟨!![g 1 1,g 0 1;g 1 0,g 0 0],by
  have h : g 0 0*g 1 1-g 0 1*g 1 0=1 := by
    simpa only [Matrix.det_fin_two] using g.property
  simpa only [Matrix.det_fin_two_of,mul_comm] using h⟩

variable (p : ℕ)

lemma map_flip_entry (g : SL2) (j k : Fin 2) :
    (mapGL (ZMod p) (flip g)) j k=((flip g) j k : ZMod p) := rfl

variable [Fact p.Prime]

/-- A genuine permutation, supplied by the projective-line action over the prime field. -/
def reindex (g : SL2) : Equiv.Perm (Index p) :=
  MulAction.toPerm (mapGL (ZMod p) (flip g))

lemma reindex_infty (g : SL2) : reindex p g ∞=
    if (g 1 0 : ZMod p)=0 then ∞ else ((g 1 1 : ZMod p)/(g 1 0 : ZMod p) : Index p) := by
  change (mapGL (ZMod p) (flip g)) • (∞ : Index p)=_
  rw [OnePoint.smul_infty_eq_ite]
  simp only [map_flip_entry]
  rfl

lemma reindex_coe (g : SL2) (b : ZMod p) : reindex p g (b : Index p)=
    if (g 1 0 : ZMod p)*b+(g 0 0 : ZMod p)=0 then ∞ else
      (((g 1 1 : ZMod p)*b+(g 0 1 : ZMod p))/((g 1 0 : ZMod p)*b+(g 0 0 : ZMod p)) : Index p) := by
  change (mapGL (ZMod p) (flip g)) • (b : Index p)=_
  rw [OnePoint.smul_some_eq_ite]
  simp only [map_flip_entry]
  rfl

end DirichletWeylBound.PrimeHeckeRepresentatives
