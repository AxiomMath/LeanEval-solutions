module

public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaOddVectorSourceAction
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaOddVectorMass

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.TernaryThetaOddVectorSource
open Matrix UpperHalfPlane CongruenceSubgroup TernaryTraceZero TernaryThetaInvariant
open TernaryThetaOddDiscriminant TernaryThetaOddCosetArithmetic
open TernaryThetaOddVectorKernel TernaryThetaOddVectorDecomposition TernaryThetaOddVectorSourceAction
open scoped MatrixGroups

/-- The actual fiber of integral dual coordinates over a discriminant class. -/
abbrev Fiber (N : ℕ) (r : Residues N) := {v : Fin 3→ℤ // residue N v=r}

def fiberParameter (N : ℕ) (r : Residues N) (w : Fin 3→ℤ) : Fiber N r :=
  ⟨representative N r+scale N w,by
    rw [map_add,residue_representative,(residue_zero_iff N _).mpr ⟨w,rfl⟩,add_zero]⟩

lemma fiberParameter_bijective (N : ℕ) [NeZero N] (r : Residues N) :
    Function.Bijective (fiberParameter N r) := by
  constructor
  · intro v w h
    have hs : scale N v=scale N w := add_left_cancel (congrArg Subtype.val h)
    exact scale_injective N hs
  · intro v
    obtain ⟨w,hw⟩ := residue_eq_exists_shift N v.val (representative N r)
      (v.property.trans (residue_representative N r).symm)
    exact ⟨w,Subtype.ext hw.symm⟩

def fiberEquiv (N : ℕ) [NeZero N] (r : Residues N) : (Fin 3→ℤ) ≃ Fiber N r :=
  Equiv.ofBijective (fiberParameter N r) (fiberParameter_bijective N r)

lemma fiberEquiv_apply (N : ℕ) [NeZero N] (r : Residues N) (w : Fin 3→ℤ) :
    (fiberEquiv N r w).val=representative N r+scale N w := rfl

/-- Bijective conjugation on the actual integral dual coordinates. -/
def actionEquiv {N : ℕ} [NeZero N] (g : SourceGroup N) : (Fin 3→ℤ) ≃ (Fin 3→ℤ) where
  toFun := action g
  invFun := action g⁻¹
  left_inv v := by rw [←action_mul,inv_mul_cancel,action_one]
  right_inv v := by rw [←action_mul,mul_inv_cancel,action_one]

/-- Principal conjugation preserves each actual discriminant fiber. -/
def fiberAction {N : ℕ} [NeZero N] (g : SourceGroup N) (r : Residues N) : Fiber N r ≃ Fiber N r :=
  (actionEquiv g).subtypeEquiv (by
    intro v
    change residue N v=r ↔ residue N (action g v)=r
    rw [residue_action])

/-- Reindexing the original integer summation variable inside a fixed coset. -/
def reindex {N : ℕ} [NeZero N] (g : SourceGroup N) (r : Residues N) : (Fin 3→ℤ) ≃ (Fin 3→ℤ) :=
  (fiberEquiv N r).trans ((fiberAction g r).trans (fiberEquiv N r).symm)

lemma reindex_coordinates {N : ℕ} [NeZero N] (g : SourceGroup N) (r : Residues N) (w : Fin 3→ℤ) :
    representative N r+scale N (reindex g r w)=
      action g (representative N r+scale N w) := by
  have h := (fiberEquiv N r).apply_symm_apply (fiberAction g r (fiberEquiv N r w))
  exact congrArg Subtype.val h

lemma point_action {N : ℕ} [NeZero N] (g : SourceGroup N) (r : Residues N) (w : Fin 3→ℤ) :
    point N r (reindex g r w)=conjugate (realMatrix g.val) (point N r w) := by
  unfold point
  rw [reindex_coordinates,realParameter_action]

lemma term_action {N : ℕ} [NeZero N] (g : SourceGroup N) (r : Residues N) (z τ : ℍ) (w : Fin 3→ℤ) :
    TernaryThetaOddVectorKernel.term N r (g.val • z) τ (reindex g r w)=
      TernaryThetaOddVectorKernel.term N r z τ w := by
  unfold TernaryThetaOddVectorKernel.term
  rw [point_action,←realMatrix_smul,TernaryThetaOddSchwartz.test_invariant]

lemma raw_invariant {N : ℕ} [NeZero N] (g : SourceGroup N) (r : Residues N) (z τ : ℍ) :
    TernaryThetaOddVectorKernel.raw N r (g.val • z) τ=TernaryThetaOddVectorKernel.raw N r z τ := by
  unfold TernaryThetaOddVectorKernel.raw
  rw [←(reindex g r).tsum_eq (fun w => TernaryThetaOddVectorKernel.term N r (g.val • z) τ w)]
  exact tsum_congr (term_action g r z τ)

lemma normalized_invariant {N : ℕ} [NeZero N] (g : SourceGroup N) (r : Residues N) (z τ : ℍ) :
    TernaryThetaOddVectorKernel.normalized N r (g.val • z) τ=
      TernaryThetaOddVectorKernel.normalized N r z τ := by
  rw [TernaryThetaOddVectorKernel.normalized,TernaryThetaOddVectorKernel.normalized,raw_invariant]

lemma componentMass_invariant {N : ℕ} [NeZero N] (g : SourceGroup N) (z τ : ℍ) :
    TernaryThetaOddVectorMass.componentMass N (g.val • z) τ=
      TernaryThetaOddVectorMass.componentMass N z τ := by
  simp only [TernaryThetaOddVectorMass.componentMass,normalized_invariant]

lemma peterssonMass_invariant {N : ℕ} [NeZero N] (g : SourceGroup N) (z τ : ℍ) :
    TernaryThetaOddVectorMass.peterssonMass N (g.val • z) τ=
      TernaryThetaOddVectorMass.peterssonMass N z τ := by
  simp only [TernaryThetaOddVectorMass.peterssonMass,componentMass_invariant]

end DirichletWeylBound.TernaryThetaOddVectorSource
