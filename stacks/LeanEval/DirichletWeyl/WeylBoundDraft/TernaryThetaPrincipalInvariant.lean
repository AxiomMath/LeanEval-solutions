module
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaDualAction

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.TernaryThetaPrincipalInvariant
open Matrix UpperHalfPlane CongruenceSubgroup TernaryTraceZero TernaryThetaMajorant
open TernaryThetaDual TernaryThetaDiscriminant TernaryThetaCosetArithmetic
open TernaryThetaCosetKernel TernaryThetaInvariant TernaryThetaDualAction
open TernaryThetaPartialDerivatives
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
    have hN : (N:ℤ)≠0 := by exact_mod_cast NeZero.ne N
    funext i
    fin_cases i
    · exact mul_left_cancel₀ (by norm_num : (2:ℤ)≠0) (congrFun hs 0)
    · exact mul_left_cancel₀ hN (congrFun hs 1)
    · exact mul_left_cancel₀ hN (congrFun hs 2)
  · intro v
    obtain ⟨w,hw⟩ := residue_eq_exists_shift N v.val (representative N r)
      (v.property.trans (residue_representative N r).symm)
    exact ⟨w,Subtype.ext hw.symm⟩

def fiberEquiv (N : ℕ) [NeZero N] (r : Residues N) : (Fin 3→ℤ) ≃ Fiber N r :=
  Equiv.ofBijective (fiberParameter N r) (fiberParameter_bijective N r)

lemma fiberEquiv_apply (N : ℕ) [NeZero N] (r : Residues N) (w : Fin 3→ℤ) :
    (fiberEquiv N r w).val=representative N r+scale N w := rfl

/-- Bijective conjugation on the actual integral dual coordinates. -/
def actionEquiv {N : ℕ} [NeZero N] (g : Gamma0 N) : (Fin 3→ℤ) ≃ (Fin 3→ℤ) where
  toFun := action g
  invFun := action g⁻¹
  left_inv v := by rw [←action_mul,inv_mul_cancel,action_one]
  right_inv v := by rw [←action_mul,mul_inv_cancel,action_one]

/-- Principal conjugation preserves each actual discriminant fiber. -/
def fiberAction {N : ℕ} [NeZero N] (g : Gamma N) (r : Residues N) : Fiber N r ≃ Fiber N r :=
  (actionEquiv (principal g)).subtypeEquiv (by
    intro v
    change residue N v=r ↔ residue N (action (principal g) v)=r
    rw [residue_principal])

/-- Reindexing the original integer summation variable inside a fixed coset. -/
def reindex {N : ℕ} [NeZero N] (g : Gamma N) (r : Residues N) : (Fin 3→ℤ) ≃ (Fin 3→ℤ) :=
  (fiberEquiv N r).trans ((fiberAction g r).trans (fiberEquiv N r).symm)

lemma reindex_coordinates {N : ℕ} [NeZero N] (g : Gamma N) (r : Residues N) (w : Fin 3→ℤ) :
    representative N r+scale N (reindex g r w)=
      action (principal g) (representative N r+scale N w) := by
  have h := (fiberEquiv N r).apply_symm_apply (fiberAction g r (fiberEquiv N r w))
  exact congrArg Subtype.val h

lemma point_action {N : ℕ} [NeZero N] (g : Gamma N) (r : Residues N) (w : Fin 3→ℤ) :
    point N r (reindex g r w)=conjugate (realMatrix g.val) (point N r w) := by
  unfold point
  rw [reindex_coordinates,realParameter_action]
  rfl

lemma term_action {N : ℕ} [NeZero N] (g : Gamma N) (r : Residues N) (z τ : ℍ) (w : Fin 3→ℤ) :
    TernaryThetaCosetKernel.term N r (g.val • z) τ (reindex g r w)=
      TernaryThetaCosetKernel.term N r z τ w := by
  unfold TernaryThetaCosetKernel.term scalarTerm uFactor vFactor
  rw [point_action,←realMatrix_smul,TernaryThetaMajorant.invariant,quadratic_conjugate]

lemma raw_invariant {N : ℕ} [NeZero N] (g : Gamma N) (r : Residues N) (z τ : ℍ) :
    TernaryThetaCosetKernel.raw N r (g.val • z) τ=TernaryThetaCosetKernel.raw N r z τ := by
  unfold TernaryThetaCosetKernel.raw
  rw [←(reindex g r).tsum_eq (fun w => TernaryThetaCosetKernel.term N r (g.val • z) τ w)]
  exact tsum_congr (term_action g r z τ)

lemma normalized_invariant {N : ℕ} [NeZero N] (g : Gamma N) (r : Residues N) (z τ : ℍ) :
    TernaryThetaCosetKernel.normalized N r (g.val • z) τ=
      TernaryThetaCosetKernel.normalized N r z τ := by
  rw [TernaryThetaCosetKernel.normalized,TernaryThetaCosetKernel.normalized,raw_invariant]

end DirichletWeylBound.TernaryThetaPrincipalInvariant
