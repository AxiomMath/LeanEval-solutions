module
public import LeanEval.DirichletWeyl.WeylBoundDraft.AffineSplitSelector
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaCosetKernel
import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaCosetRegularity

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.AffineThetaZeroVector
open Matrix TernaryThetaLattice TernaryGaussianLattice

/-- The literal affine congruence excludes the zero vector at every level, including level one. -/
lemma not_selected_zero (N : ℕ) : ¬AffineSplitSelector.selected N (0 : Fin 3→ℤ) := by
  intro h
  have hh := (dvd_mul_right (2:ℤ) (N:ℤ)).trans h.2.2
  norm_num at hh

lemma point_eq_zero_iff (N : ℕ) [NeZero N] (w : Fin 3→ℤ) :
    TernaryThetaCosetKernel.point N 0 w=0 ↔ w=0 := by
  rw [TernaryThetaCosetRegularity.point_zero]
  constructor
  · intro h
    have hp : parameter N w=parameter N 0 := by
      apply Subtype.ext
      funext i
      have hi := congrFun h i
      change ((parameter N w).val i:ℝ)=0 at hi
      have hi' : (parameter N w).val i=0 := by exact_mod_cast hi
      rw [hi']
      fin_cases i <;> simp [parameter]
    exact parameter_injective N hp
  · rintro rfl
    ext i
    fin_cases i <;> simp [real,parameter]

end DirichletWeylBound.AffineThetaZeroVector
