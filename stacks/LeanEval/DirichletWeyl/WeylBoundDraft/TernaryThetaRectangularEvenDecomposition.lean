module

public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaRectangularEvenKernel
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaRectangularVectorDecomposition

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.TernaryThetaRectangularEvenDecomposition
open UpperHalfPlane TernaryThetaRectangularDiscriminant TernaryThetaRectangularCosetArithmetic
open TernaryThetaRectangularEvenKernel TernaryThetaRectangularVectorDecomposition
open TernaryThetaRectangularVectorKernel (realParameter)

lemma summable_coset_weight (M N : ℕ) [NeZero M] [NeZero N] (z τ : ℍ) (A : Residues M N→ℂ) :
    Summable (fun p : Residues M N × (Fin 3→ℤ) => A p.1*term M N p.1 z τ p.2) := by
  apply Summable.of_norm
  apply (summable_prod_of_nonneg (fun p => norm_nonneg (A p.1*term M N p.1 z τ p.2))).mpr
  constructor
  · intro r
    exact ((TernaryThetaRectangularEvenKernel.summable M N r z τ).mul_left (A r)).norm
  · exact hasSum_fintype _ |>.summable

/-- Exact finite-residue decomposition of the actual dual lattice sum. -/
lemma sum_dual_cosets (M N : ℕ) [NeZero M] [NeZero N] (z τ : ℍ) (A : Residues M N→ℂ) :
    (∑'v : Fin 3→ℤ,A (residue M N v)*TernaryThetaSchwartz.gaussian z τ (realParameter M N v))=
      ∑r : Residues M N,A r*raw M N r z τ := by
  rw [←(cosetEquiv M N).tsum_eq]
  have he : (fun p : Residues M N × (Fin 3→ℤ) =>
      A (residue M N (cosetEquiv M N p))*TernaryThetaSchwartz.gaussian z τ (realParameter M N (cosetEquiv M N p)))=
    (fun p => A p.1*term M N p.1 z τ p.2) := by
    funext p
    rw [cosetEquiv_apply,residue_shift]
    rfl
  rw [he,(summable_coset_weight M N z τ A).tsum_prod]
  rw [tsum_fintype (f:=fun r : Residues M N => ∑'w : Fin 3→ℤ,A r*term M N r z τ w)]
  apply Finset.sum_congr rfl
  intro r _
  change (∑'w : Fin 3→ℤ,A r*term M N r z τ w)=A r*(∑'w : Fin 3→ℤ,term M N r z τ w)
  exact tsum_mul_left

end DirichletWeylBound.TernaryThetaRectangularEvenDecomposition
