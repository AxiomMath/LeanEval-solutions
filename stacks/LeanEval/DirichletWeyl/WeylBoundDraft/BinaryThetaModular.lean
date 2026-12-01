module

public import LeanEval.DirichletWeyl.WeylBoundDraft.BinaryResidueAction
public import LeanEval.DirichletWeyl.WeylBoundDraft.BinaryEpsteinContinuation

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.BinaryThetaModular
open Complex UpperHalfPlane Matrix.SpecialLinearGroup BinaryPeriodicTheta BinaryThetaInversion
open BinaryThetaDecay BinaryThetaFEPair BinaryEpsteinContinuation BinaryResidueAction MultidimensionalPoisson
open scoped MatrixGroups

variable (q : ℕ) [NeZero q]

/-- Exact inverse finite-coordinate pullback associated to a modular change of the spatial variable. -/
def pullback (g : SL(2,ℤ)) (A : (Fin 2→Fin q)→ℂ) : (Fin 2→Fin q)→ℂ :=
  fun a=>A (action q g⁻¹ a)

/-- Genuine full theta covariance, proved by the literal integer lattice permutation. -/
lemma theta_covariance (g : SL(2,ℤ)) (A : (Fin 2→Fin q)→ℂ) (z : ℍ) (t : ℝ) :
    theta q A (g • z) t=theta q (pullback q g A) z t := by
  unfold theta pullback
  rw [←(BinaryLatticeAction.equivalence g⁻¹).tsum_eq]
  apply tsum_congr
  intro n
  change A (residues 2 q (BinaryLatticeAction.act g⁻¹ n))*
      Complex.exp (-((Real.pi*t:ℝ):ℂ)*(BinaryGaussianCoordinates.quadratic (g • z)
        (latticePoint 2 1 (BinaryLatticeAction.act g⁻¹ n)):ℂ))=_
  rw [BinaryLatticeAction.quadratic_act,BinaryLatticeAction.act_mul,inv_mul_cancel,
    BinaryLatticeAction.act_one,←action_residues]

lemma zeroTerm_pullback (g : SL(2,ℤ)) (A : (Fin 2→Fin q)→ℂ) :
    zeroTerm q (pullback q g A)=zeroTerm q A := by
  unfold zeroTerm pullback
  rw [action_residues]
  simp only [BinaryLatticeAction.act,Pi.zero_apply,zero_mul,add_zero]
  congr 2
  funext i
  fin_cases i <;> rfl

lemma zeroTerm_transform (A : (Fin 2→Fin q)→ℂ) : zeroTerm q (transform q A)=∑ a,A a := by
  simp [zeroTerm,transform,residue_cast]

lemma zeroTerm_transform_pullback (g : SL(2,ℤ)) (A : (Fin 2→Fin q)→ℂ) :
    zeroTerm q (transform q (pullback q g A))=zeroTerm q (transform q A) := by
  rw [zeroTerm_transform,zeroTerm_transform]
  exact (action q g⁻¹).sum_comp A

/-- Actual modular covariance of the completed continuation follows from its defining Mellin
integrand and the two genuine finite constant terms. -/
lemma completed_covariance (g : SL(2,ℤ)) (A : (Fin 2→Fin q)→ℂ) (z : ℍ) (s : ℂ) :
    completed q A (g • z) s=completed q (pullback q g A) z s := by
  unfold completed WeakFEPair.Λ WeakFEPair.Λ₀ WeakFEPair.f_modif
  simp only [pair,normalized,theta_covariance,zeroTerm_pullback,zeroTerm_transform_pullback]

end DirichletWeylBound.BinaryThetaModular
