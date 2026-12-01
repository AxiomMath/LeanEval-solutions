module

public import LeanEval.DirichletWeyl.WeylBoundDraft.PrimeHeckeRepresentatives
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.PrimeHeckeReduction
open Matrix Matrix.SpecialLinearGroup OnePoint PrimeHeckeRepresentatives
open scoped MatrixGroups
variable (p : ℕ) [Fact p.Prime]

/-- The numerator of the genuine integral right-coset correction. -/
def numerator (g : SL2) (i : Index p) : Mat2 := matrix p i*g.val*adjoint p (reindex p g i)

/-- The projective-line permutation forces every correction numerator to vanish modulo p. -/
lemma numerator_mod (g : SL2) (i : Index p) :
    (numerator p g i).map (Int.castRingHom (ZMod p))=0 := by
  induction i using OnePoint.rec with
  | infty =>
    rw [numerator,reindex_infty]
    split_ifs with h
    · ext j k
      fin_cases j <;> fin_cases k <;>
        simp [matrix,adjoint,Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_two,h]
    · ext j k
      fin_cases j <;> fin_cases k <;>
        simp [matrix,adjoint,Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_two]
      all_goals field_simp [h]
      all_goals ring
  | coe b =>
    rw [numerator,reindex_coe]
    split_ifs with h
    · ext j k
      fin_cases j <;> fin_cases k <;>
        simp [matrix,adjoint,Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_two]
      all_goals linear_combination h
    · have h' : (g 0 0 : ZMod p)+b*(g 1 0 : ZMod p) ≠ 0 := by
        simpa only [mul_comm,add_comm] using h
      ext j k
      fin_cases j <;> fin_cases k <;>
        simp [matrix,adjoint,Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_two]
      all_goals ring_nf
      all_goals field_simp [h']
      all_goals ring

lemma numerator_dvd (g : SL2) (i : Index p) (j k : Fin 2) : (p:ℤ)∣numerator p g i j k := by
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
  exact congrFun (congrFun (numerator_mod p g i) j) k

/-- Entrywise exact division of the real coset numerator, not an assumed integral factor. -/
def correction (g : SL2) (i : Index p) : Mat2 := fun j k => numerator p g i j k/(p:ℤ)

lemma correction_mul (g : SL2) (i : Index p) : (p:ℤ) • correction p g i=numerator p g i := by
  ext j k
  exact Int.mul_ediv_cancel' (numerator_dvd p g i j k)

/-- Exact integer factorization of every determinant-p right translate. -/
theorem factorization (g : SL2) (i : Index p) : correction p g i*matrix p (reindex p g i)=matrix p i*g.val := by
  have hp : (p:ℤ)≠0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have h : (p:ℤ) • (correction p g i*matrix p (reindex p g i))=(p:ℤ) • (matrix p i*g.val) := by
    rw [← Matrix.smul_mul,correction_mul,numerator,Matrix.mul_assoc,adjoint_mul,Matrix.mul_smul,Matrix.mul_one]
  ext j k
  exact mul_left_cancel₀ hp (congrFun (congrFun h j) k)

lemma correction_det (g : SL2) (i : Index p) : (correction p g i).det=1 := by
  have h := congrArg Matrix.det (factorization p g i)
  rw [Matrix.det_mul,Matrix.det_mul,det_matrix,det_matrix,g.property,mul_one] at h
  have hp : (p:ℤ)≠0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  exact mul_right_cancel₀ hp (h.trans (one_mul _).symm)

/-- The actual integral special-linear correction. -/
def gamma (g : SL2) (i : Index p) : SL2 := ⟨correction p g i,correction_det p g i⟩

lemma gamma_factorization (g : SL2) (i : Index p) :
    (gamma p g i).val*matrix p (reindex p g i)=matrix p i*g.val := factorization p g i

end DirichletWeylBound.PrimeHeckeReduction
