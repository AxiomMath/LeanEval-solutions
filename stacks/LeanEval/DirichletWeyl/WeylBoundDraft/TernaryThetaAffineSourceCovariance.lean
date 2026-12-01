module

public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaAffineSourceAction
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaRectangularVectorSource
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaRectangularEvenKernel

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.TernaryThetaAffineSourceCovariance
open Matrix UpperHalfPlane CongruenceSubgroup TernaryTraceZero TernaryThetaInvariant
open TernaryThetaAffineCoordinates TernaryThetaRectangularDiscriminant
open TernaryThetaRectangularCosetArithmetic TernaryThetaRectangularVectorKernel
open TernaryThetaRectangularVectorSource (Fiber fiberEquiv fiberEquiv_apply)
open TernaryThetaSelectedDilation TernaryThetaAffineSourceAction TernaryThetaAffineSourceDual

/-- Actual conjugation carries a dual fiber to its source-transformed discriminant fiber. -/
def fiberAction {N : ℕ} [NeZero N] (g : Gamma0 N) (r : Residues (width N) (period N)) :
    Fiber (width N) (period N) r ≃ Fiber (width N) (period N) (act g r) :=
  (actionEquiv g).subtypeEquiv (by
    intro v
    change residue (width N) (period N) v=r ↔
      residue (width N) (period N) (action g v)=act g r
    rw [←act_residue]
    constructor
    · intro h;rw [h]
    · intro h;exact (perm g).injective h)

def reindex {N : ℕ} [NeZero N] (g : Gamma0 N) (r : Residues (width N) (period N)) :
    (Fin 3→ℤ) ≃ (Fin 3→ℤ) :=
  (fiberEquiv (width N) (period N) r).trans
    ((fiberAction g r).trans (fiberEquiv (width N) (period N) (act g r)).symm)

lemma reindex_coordinates {N : ℕ} [NeZero N] (g : Gamma0 N)
    (r : Residues (width N) (period N)) (w : Fin 3→ℤ) :
    representative (width N) (period N) (act g r)+scale (width N) (period N) (reindex g r w)=
      action g (representative (width N) (period N) r+scale (width N) (period N) w) := by
  have h := (fiberEquiv (width N) (period N) (act g r)).apply_symm_apply
    (fiberAction g r (fiberEquiv (width N) (period N) r w))
  exact congrArg Subtype.val h

lemma physical_point_action {N : ℕ} [NeZero N] (g : Gamma0 N)
    (r : Residues (width N) (period N)) (w : Fin 3→ℤ) :
    dilateVector (point (width N) (period N) (act g r) (reindex g r w))=
      conjugate (realMatrix g.val) (dilateVector (point (width N) (period N) r w)) := by
  unfold point
  rw [reindex_coordinates]
  exact parameter_action g _

lemma odd_term_covariance {N : ℕ} [NeZero N] (g : Gamma0 N)
    (r : Residues (width N) (period N)) (z τ : ℍ) (w : Fin 3→ℤ) :
    term (width N) (period N) (act g r) (halfSource (g.val • z)) τ (reindex g r w)=
      term (width N) (period N) r (halfSource z) τ w := by
  unfold term
  rw [←test_dilate,physical_point_action,←realMatrix_smul,TernaryThetaOddSchwartz.test_invariant,test_dilate]

lemma even_term_covariance {N : ℕ} [NeZero N] (g : Gamma0 N)
    (r : Residues (width N) (period N)) (z τ : ℍ) (w : Fin 3→ℤ) :
    TernaryThetaRectangularEvenKernel.term (width N) (period N) (act g r)
      (halfSource (g.val • z)) τ (reindex g r w)=
      TernaryThetaRectangularEvenKernel.term (width N) (period N) r (halfSource z) τ w := by
  unfold TernaryThetaRectangularEvenKernel.term
  rw [←gaussian_dilate,physical_point_action,←realMatrix_smul,←gaussian_dilate]
  simp only [TernaryThetaSchwartz.gaussian_apply,TernaryThetaPartialDerivatives.scalarTerm,
    TernaryThetaPartialDerivatives.uFactor,TernaryThetaPartialDerivatives.vFactor,
    quadratic_conjugate,TernaryThetaMajorant.invariant]

lemma odd_raw_covariance {N : ℕ} [NeZero N] (g : Gamma0 N)
    (r : Residues (width N) (period N)) (z τ : ℍ) :
    raw (width N) (period N) (act g r) (halfSource (g.val • z)) τ=
      raw (width N) (period N) r (halfSource z) τ := by
  unfold raw
  rw [←(reindex g r).tsum_eq (fun w=>term (width N) (period N) (act g r) (halfSource (g.val • z)) τ w)]
  exact tsum_congr (odd_term_covariance g r z τ)

lemma even_raw_covariance {N : ℕ} [NeZero N] (g : Gamma0 N)
    (r : Residues (width N) (period N)) (z τ : ℍ) :
    TernaryThetaRectangularEvenKernel.raw (width N) (period N) (act g r) (halfSource (g.val • z)) τ=
      TernaryThetaRectangularEvenKernel.raw (width N) (period N) r (halfSource z) τ := by
  unfold TernaryThetaRectangularEvenKernel.raw
  rw [←(reindex g r).tsum_eq (fun w=>TernaryThetaRectangularEvenKernel.term
    (width N) (period N) (act g r) (halfSource (g.val • z)) τ w)]
  exact tsum_congr (even_term_covariance g r z τ)

/-- Genuine covariance under the original source subgroup, not individual raw component invariance. -/
lemma odd_covariance {N : ℕ} [NeZero N] (g : Gamma0 N)
    (r : Residues (width N) (period N)) (z τ : ℍ) :
    normalized (width N) (period N) (act g r) (halfSource (g.val • z)) τ=
      normalized (width N) (period N) r (halfSource z) τ := by
  rw [TernaryThetaRectangularVectorKernel.normalized,TernaryThetaRectangularVectorKernel.normalized,odd_raw_covariance]

lemma even_covariance {N : ℕ} [NeZero N] (g : Gamma0 N)
    (r : Residues (width N) (period N)) (z τ : ℍ) :
    TernaryThetaRectangularEvenKernel.normalized (width N) (period N) (act g r) (halfSource (g.val • z)) τ=
      TernaryThetaRectangularEvenKernel.normalized (width N) (period N) r (halfSource z) τ := by
  rw [TernaryThetaRectangularEvenKernel.normalized,TernaryThetaRectangularEvenKernel.normalized,even_raw_covariance]

end DirichletWeylBound.TernaryThetaAffineSourceCovariance
