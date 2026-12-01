module

public import LeanEval.DirichletWeyl.WeylBoundDraft.BinaryPrimitiveAction
public import LeanEval.DirichletWeyl.WeylBoundDraft.FiniteTopRowAction

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.BinaryLatticeAction
open Matrix Matrix.SpecialLinearGroup UpperHalfPlane BinaryGaussianCoordinates MultidimensionalPoisson
open scoped MatrixGroups

section Algebra
variable {R : Type*} [CommRing R]

/-- The actual right action on all two-coordinate rows in the fixed (d,c) order. -/
def act (g : SL(2,R)) (n : Fin 2→R) : Fin 2→R :=
  ![n 0*g 1 1+n 1*g 0 1,n 0*g 1 0+n 1*g 0 0]

lemma act_one (n : Fin 2→R) : act 1 n=n := by
  funext i
  fin_cases i <;> simp [act]

lemma act_mul (g h : SL(2,R)) (n : Fin 2→R) : act h (act g n)=act (g*h) n := by
  funext i
  fin_cases i <;> simp [act,FiniteTopRowAction.mul_entry] <;> ring

/-- Every modular coordinate change is an actual bijection on the full lattice or finite residue square. -/
def equivalence (g : SL(2,R)) : (Fin 2→R)≃(Fin 2→R) where
  toFun := act g
  invFun := act g⁻¹
  left_inv n := by rw [act_mul,mul_inv_cancel,act_one]
  right_inv n := by rw [act_mul,inv_mul_cancel,act_one]

lemma act_scale (g : SL(2,R)) (a : R) (n : Fin 2→R) :
    act g (fun i=>a*n i)=fun i=>a*act g n i := by
  funext i
  fin_cases i <;> simp [act] <;> ring

end Algebra

lemma primitive_quadratic (g : SL(2,ℤ)) (n : BinaryLatticeGCD.Primitive) (z : ℍ) :
    quadratic (g • z) (latticePoint 2 1 n.val)=quadratic z (latticePoint 2 1 (act g n.val)) := by
  change quadratic (g • z) (latticePoint 2 1 n.val)=
    quadratic z (latticePoint 2 1 (BinaryPrimitiveAction.act g n).val)
  rw [BinaryPrimitiveMatrices.quadratic_eq_inv_height,BinaryPrimitiveMatrices.quadratic_eq_inv_height,
    BinaryPrimitiveAction.height_act]

/-- Exact modular covariance of the actual binary form on every integral vector, including zero. -/
lemma quadratic_act (g : SL(2,ℤ)) (n : Fin 2→ℤ) (z : ℍ) :
    quadratic (g • z) (latticePoint 2 1 n)=quadratic z (latticePoint 2 1 (act g n)) := by
  by_cases hn : n=0
  · subst n
    simp [quadratic,latticePoint,act]
  · obtain ⟨⟨k,p⟩,hp⟩ := BinaryLatticeGCD.multiply_surjective ⟨n,hn⟩
    have he : n=(fun i=>(k:ℤ)*p.val i) := (congrArg Subtype.val hp).symm
    rw [he,act_scale,BinaryEpsteinTerms.quadratic_scale,BinaryEpsteinTerms.quadratic_scale,
      primitive_quadratic]

end DirichletWeylBound.BinaryLatticeAction
