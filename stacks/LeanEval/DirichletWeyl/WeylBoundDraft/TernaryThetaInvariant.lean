module
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaKernel

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.TernaryThetaInvariant
open Matrix UpperHalfPlane CongruenceSubgroup TernaryTraceZero
open TernaryThetaMajorant TernaryThetaLattice TernaryGaussianLattice TernaryThetaKernel
open scoped MatrixGroups

/-- The actual real matrix associated to an integral determinant-one matrix. -/
def realMatrix (g : SL(2,ℤ)) : SL(2,ℝ) := SpecialLinearGroup.map (Int.castRingHom ℝ) g

lemma realMatrix_smul (g : SL(2,ℤ)) (z : ℍ) : realMatrix g • z=g • z := by
  apply UpperHalfPlane.ext
  rw [coe_specialLinearGroup_apply,coe_specialLinearGroup_apply]
  simp [realMatrix,SpecialLinearGroup.map_apply_coe]

lemma real_conjugate (g : SL(2,ℤ)) (v : Fin 3→ℤ) :
    real (conjugate g v)=conjugate (realMatrix g) (real v) := by
  funext i
  fin_cases i <;> simp [real,realMatrix,conjugate,SpecialLinearGroup.map_apply_coe]

lemma term_action {N : ℕ} (g : Gamma0 N) (z τ : ℍ) (v : Lattice N) :
    term (g.val • z) τ (action g v)=term z τ v := by
  have hv : real (action g v).val=conjugate (realMatrix g.val) (real v.val) :=
    real_conjugate g.val v.val
  unfold term
  rw [hv,←realMatrix_smul,TernaryThetaMajorant.invariant,quadratic_conjugate]

/-- Actual arithmetic invariance of the raw convergent lattice theta sum. -/
lemma raw_invariant {N : ℕ} (g : Gamma0 N) (z τ : ℍ) : raw N (g.val • z) τ=raw N z τ := by
  unfold raw
  rw [←(reindex g).tsum_eq (fun v : Lattice N => term (g.val • z) τ v)]
  apply tsum_congr
  intro v
  exact term_action g z τ v

/-- The standard signature-(2,1) normalization, without asserting its modular transformation. -/
def normalized (N : ℕ) (z τ : ℍ) : ℂ := (Real.sqrt τ.im : ℂ)*raw N z τ

lemma normalized_invariant {N : ℕ} (g : Gamma0 N) (z τ : ℍ) :
    normalized N (g.val • z) τ=normalized N z τ := by
  rw [normalized,normalized,raw_invariant]

end DirichletWeylBound.TernaryThetaInvariant
