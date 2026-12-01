module

public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaRectangularVectorSourceAction
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaRectangularVectorMass

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.TernaryThetaRectangularVectorSource
open Matrix UpperHalfPlane CongruenceSubgroup TernaryTraceZero TernaryThetaInvariant
open TernaryThetaRectangularDiscriminant TernaryThetaRectangularCosetArithmetic
open TernaryThetaRectangularVectorKernel TernaryThetaRectangularVectorDecomposition TernaryThetaRectangularVectorSourceAction
open scoped MatrixGroups

/-- The actual fiber of integral dual coordinates over a discriminant class. -/
abbrev Fiber (A N : ℕ) (r : Residues A N) := {v : Fin 3→ℤ // residue A N v=r}

def fiberParameter (A N : ℕ) (r : Residues A N) (w : Fin 3→ℤ) : Fiber A N r :=
  ⟨representative A N r+scale A N w,by
    rw [map_add,residue_representative,(residue_zero_iff A N _).mpr ⟨w,rfl⟩,add_zero]⟩

lemma fiberParameter_bijective (A N : ℕ) [NeZero A] [NeZero N] (r : Residues A N) :
    Function.Bijective (fiberParameter A N r) := by
  constructor
  · intro v w h
    have hs : scale A N v=scale A N w := add_left_cancel (congrArg Subtype.val h)
    exact scale_injective A N hs
  · intro v
    obtain ⟨w,hw⟩ := residue_eq_exists_shift A N v.val (representative A N r)
      (v.property.trans (residue_representative A N r).symm)
    exact ⟨w,Subtype.ext hw.symm⟩

def fiberEquiv (A N : ℕ) [NeZero A] [NeZero N] (r : Residues A N) : (Fin 3→ℤ) ≃ Fiber A N r :=
  Equiv.ofBijective (fiberParameter A N r) (fiberParameter_bijective A N r)

lemma fiberEquiv_apply (A N : ℕ) [NeZero A] [NeZero N] (r : Residues A N) (w : Fin 3→ℤ) :
    (fiberEquiv A N r w).val=representative A N r+scale A N w := rfl

/-- Bijective conjugation on the actual integral dual coordinates. -/
def actionEquiv {A N : ℕ} [NeZero A] [NeZero N] (g : SourceGroup A N) : (Fin 3→ℤ) ≃ (Fin 3→ℤ) where
  toFun := action g
  invFun := action g⁻¹
  left_inv v := by rw [←action_mul,inv_mul_cancel,action_one]
  right_inv v := by rw [←action_mul,mul_inv_cancel,action_one]

/-- Principal conjugation preserves each actual discriminant fiber. -/
def fiberAction {A N : ℕ} [NeZero A] [NeZero N] (g : SourceGroup A N) (r : Residues A N) : Fiber A N r ≃ Fiber A N r :=
  (actionEquiv g).subtypeEquiv (by
    intro v
    change residue A N v=r ↔ residue A N (action g v)=r
    rw [residue_action])

/-- Reindexing the original integer summation variable inside a fixed coset. -/
def reindex {A N : ℕ} [NeZero A] [NeZero N] (g : SourceGroup A N) (r : Residues A N) : (Fin 3→ℤ) ≃ (Fin 3→ℤ) :=
  (fiberEquiv A N r).trans ((fiberAction g r).trans (fiberEquiv A N r).symm)

lemma reindex_coordinates {A N : ℕ} [NeZero A] [NeZero N] (g : SourceGroup A N) (r : Residues A N) (w : Fin 3→ℤ) :
    representative A N r+scale A N (reindex g r w)=
      action g (representative A N r+scale A N w) := by
  have h := (fiberEquiv A N r).apply_symm_apply (fiberAction g r (fiberEquiv A N r w))
  exact congrArg Subtype.val h

lemma point_action {A N : ℕ} [NeZero A] [NeZero N] (g : SourceGroup A N) (r : Residues A N) (w : Fin 3→ℤ) :
    point A N r (reindex g r w)=conjugate (realMatrix g.val) (point A N r w) := by
  unfold point
  rw [reindex_coordinates,realParameter_action]

lemma term_action {A N : ℕ} [NeZero A] [NeZero N] (g : SourceGroup A N) (r : Residues A N) (z τ : ℍ) (w : Fin 3→ℤ) :
    TernaryThetaRectangularVectorKernel.term A N r (g.val • z) τ (reindex g r w)=
      TernaryThetaRectangularVectorKernel.term A N r z τ w := by
  unfold TernaryThetaRectangularVectorKernel.term
  rw [point_action,←realMatrix_smul,TernaryThetaOddSchwartz.test_invariant]

lemma raw_invariant {A N : ℕ} [NeZero A] [NeZero N] (g : SourceGroup A N) (r : Residues A N) (z τ : ℍ) :
    TernaryThetaRectangularVectorKernel.raw A N r (g.val • z) τ=TernaryThetaRectangularVectorKernel.raw A N r z τ := by
  unfold TernaryThetaRectangularVectorKernel.raw
  rw [←(reindex g r).tsum_eq (fun w => TernaryThetaRectangularVectorKernel.term A N r (g.val • z) τ w)]
  exact tsum_congr (term_action g r z τ)

lemma normalized_invariant {A N : ℕ} [NeZero A] [NeZero N] (g : SourceGroup A N) (r : Residues A N) (z τ : ℍ) :
    TernaryThetaRectangularVectorKernel.normalized A N r (g.val • z) τ=
      TernaryThetaRectangularVectorKernel.normalized A N r z τ := by
  rw [TernaryThetaRectangularVectorKernel.normalized,TernaryThetaRectangularVectorKernel.normalized,raw_invariant]

lemma componentMass_invariant {A N : ℕ} [NeZero A] [NeZero N] (g : SourceGroup A N) (z τ : ℍ) :
    TernaryThetaRectangularVectorMass.componentMass A N (g.val • z) τ=
      TernaryThetaRectangularVectorMass.componentMass A N z τ := by
  simp only [TernaryThetaRectangularVectorMass.componentMass,normalized_invariant]

lemma peterssonMass_invariant {A N : ℕ} [NeZero A] [NeZero N] (g : SourceGroup A N) (z τ : ℍ) :
    TernaryThetaRectangularVectorMass.peterssonMass A N (g.val • z) τ=
      TernaryThetaRectangularVectorMass.peterssonMass A N z τ := by
  simp only [TernaryThetaRectangularVectorMass.peterssonMass,componentMass_invariant]

end DirichletWeylBound.TernaryThetaRectangularVectorSource
