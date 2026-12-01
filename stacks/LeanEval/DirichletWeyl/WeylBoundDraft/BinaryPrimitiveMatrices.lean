module

public import LeanEval.DirichletWeyl.WeylBoundDraft.BinaryEpsteinPrimitive
public import LeanEval.DirichletWeyl.WeylBoundDraft.PoincareSeries

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.BinaryPrimitiveMatrices
open Complex UpperHalfPlane Matrix Matrix.SpecialLinearGroup
open BinaryLatticeGCD BinaryGaussianCoordinates MultidimensionalPoisson
open scoped MatrixGroups

/-- An actual determinant-one completion of every primitive integer vector in (d,c) order. -/
def representative (n : BinaryLatticeGCD.Primitive) : SL(2,ℤ) :=
  ⟨!![Int.gcdA (n.val 0) (n.val 1),-Int.gcdB (n.val 0) (n.val 1);n.val 1,n.val 0],by
    rw [Matrix.det_fin_two_of]
    have h := Int.gcd_eq_gcd_ab (n.val 0) (n.val 1)
    rw [n.property] at h
    push_cast at h
    linear_combination -h⟩

lemma representative_row (n : BinaryLatticeGCD.Primitive) :
    (representative n) 1= ![n.val 1,n.val 0] := rfl

/-- The actual binary form is exactly the reciprocal height of its completed integral matrix. -/
lemma quadratic_eq_inv_height (z : ℍ) (n : BinaryLatticeGCD.Primitive) :
    quadratic z (latticePoint 2 1 n.val)=((representative n • z).im)⁻¹ := by
  rw [PoincareSeries.im_smul,PoincareSeries.normSq_denominator]
  change quadratic z (latticePoint 2 1 n.val)=
    (z.im/(((n.val 1:ℝ)*z.im)^2+((n.val 1:ℝ)*z.re+(n.val 0:ℝ))^2))⁻¹
  simp only [quadratic,latticePoint,one_mul]
  rw [inv_div]
  field_simp
  ring

variable (q : ℕ) [NeZero q]

/-- Exact original hyperbolic-height form of each primitive term, retaining q^s. -/
lemma term_eq_height (A : (Fin 2→Fin q)→ℂ) (z : ℍ) (s : ℂ) (n : BinaryLatticeGCD.Primitive) :
    BinaryEpsteinTerms.term q A z s n.val=
      (q:ℂ)^s*(A (residues 2 q n.val)*(((representative n • z).im:ℝ):ℂ)^s) := by
  rw [BinaryEpsteinTerms.term,quadratic_eq_inv_height,Complex.ofReal_div,
    Complex.div_cpow_ofReal_nonneg (inv_nonneg.mpr (representative n • z).im_pos.le) (Nat.cast_nonneg q),
    Complex.ofReal_inv,Complex.inv_cpow_ofReal_nonneg (representative n • z).im_pos.le,
    Complex.ofReal_natCast,div_div_eq_mul_div,div_inv_eq_mul]
  ring

/-- The actual primitive Epstein series is a true weighted sum of Mobius heights. -/
lemma primitive_eq_height (A : (Fin 2→Fin q)→ℂ) (z : ℍ) (s : ℂ) :
    BinaryEpsteinPrimitive.primitive q A z s=(q:ℂ)^s*
      ∑' n : BinaryLatticeGCD.Primitive,A (residues 2 q n.val)*(((representative n • z).im:ℝ):ℂ)^s := by
  unfold BinaryEpsteinPrimitive.primitive
  simp only [term_eq_height,tsum_mul_left]

end DirichletWeylBound.BinaryPrimitiveMatrices
