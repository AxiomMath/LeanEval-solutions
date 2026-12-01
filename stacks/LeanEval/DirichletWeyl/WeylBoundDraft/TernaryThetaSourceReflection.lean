module
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaCosetKernel
import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaCoordinates

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.TernaryThetaSourceReflection
open UpperHalfPlane TernaryTraceZero TernaryThetaMajorant TernaryThetaCoordinates
open TernaryThetaCosetKernel TernaryThetaCosetArithmetic TernaryThetaDiscriminant
open TernaryThetaPartialDerivatives

/-- Reflection in the first tracezero coordinate, preserving each original dual coset. -/
def sigma (w : Fin 3 → ℝ) : Fin 3 → ℝ := ![-w 0,w 1,w 2]

lemma quadratic_sigma (w : Fin 3 → ℝ) : quadratic (sigma w)=quadratic w := by
  simp [quadratic,sigma]

lemma majorant_reflection (z : ℍ) (w : Fin 3 → ℝ) :
    majorant (J • z) (sigma w)=majorant z w := by
  have hx : (J • z).re= -z.re := by change ((J • z:ℍ):ℂ).re= -z.re; rw [coe_J_smul];rfl
  have hy : (J • z).im=z.im := by change ((J • z:ℍ):ℂ).im=z.im; rw [coe_J_smul];simp
  rw [majorant_coordinates,majorant_coordinates]
  simp [sigma,hx,hy]
  ring

lemma scalar_reflection (z : ℍ) (u v : ℝ) (w : Fin 3 → ℝ) :
    scalarTerm (J • z) u v (sigma w)=scalarTerm z u v w := by
  simp only [scalarTerm,uFactor,vFactor,quadratic_sigma,majorant_reflection]

/-- Literal integer reindexing; only the first coordinate changes. -/
def reindex (N : ℕ) (r : Residues N) : (Fin 3 → ℤ) ≃ (Fin 3 → ℤ) where
  toFun w := ![-w 0-representative N r 0,w 1,w 2]
  invFun w := ![-w 0-representative N r 0,w 1,w 2]
  left_inv w := by funext i;fin_cases i <;> simp
  right_inv w := by funext i;fin_cases i <;> simp

lemma point_reindex (N : ℕ) [NeZero N] (r : Residues N) (w : Fin 3 → ℤ) :
    point N r (reindex N r w)=sigma (point N r w) := by
  rw [point_eq_shift,point_eq_shift]
  funext i
  fin_cases i <;> simp [realParameter_formula,TernaryThetaPolar.embed,TernaryGaussianLattice.real,
    sigma,reindex]
  ring

lemma term_reflection (N : ℕ) [NeZero N] (r : Residues N) (z τ : ℍ)
    (w : Fin 3 → ℤ) : term N r (J • z) τ (reindex N r w)=term N r z τ w := by
  rw [term,point_reindex,scalar_reflection]
  rfl

/-- Every original residue component of the genuine infinite kernel is source-even. -/
lemma raw_reflection (N : ℕ) [NeZero N] (r : Residues N) (z τ : ℍ) :
    raw N r (J • z) τ=raw N r z τ := by
  unfold raw
  rw [←(reindex N r).tsum_eq (fun w => term N r (J • z) τ w)]
  simp_rw [term_reflection]

lemma normalized_reflection (N : ℕ) [NeZero N] (r : Residues N) (z τ : ℍ) :
    normalized N r (J • z) τ=normalized N r z τ := by
  simp only [normalized,raw_reflection]

end DirichletWeylBound.TernaryThetaSourceReflection
