module

public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaRectangularVectorTranslation

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.TernaryThetaRectangularVectorPhase
open TernaryThetaPolar TernaryThetaRectangularDual TernaryThetaRectangularDiscriminant TernaryThetaRectangularCosetArithmetic
open TernaryThetaRectangularVectorKernel TernaryThetaCosetTranslation

lemma polar_realParameter (M N : ℕ) (v w : Fin 3→ℤ) :
    polar (realParameter M N v) (realParameter M N w)=((polar (parameter M N v) (parameter M N w):ℚ):ℝ) := by
  simp [realParameter,polar]

/-- Exact positive Fourier synthesis matrix on the genuine discriminant group. -/
def sPhase (M N : ℕ) (r s : Residues M N) : ℂ :=
  e (polar (realParameter M N (representative M N r)) (realParameter M N (representative M N s)))

lemma sPhase_residue (M N : ℕ) [NeZero M] [NeZero N] (r : Residues M N) (v : Fin 3→ℤ) :
    e (polar (realParameter M N (representative M N r)) (realParameter M N v))=sPhase M N r (residue M N v) := by
  apply e_eq_of_integral_sub
  rw [polar_realParameter,polar_realParameter]
  obtain ⟨m,hm⟩ := polar_residue_integral M N (representative M N r) (representative M N r)
    v (representative M N (residue M N v)) rfl (residue_representative M N (residue M N v)).symm
  exact ⟨m,by exact_mod_cast hm⟩

lemma sPhase_formula (M N : ℕ) (r s : Residues M N) :
    sPhase M N r s=e ((representative M N r 0:ℝ)*(representative M N s 0:ℝ)/(2*(M:ℝ)^2)+
      ((representative M N r 1:ℝ)*(representative M N s 2:ℝ)+
      (representative M N r 2:ℝ)*(representative M N s 1:ℝ))/(N:ℝ)) := by
  rw [sPhase,polar_realParameter,polar_parameter]
  push_cast
  rfl

lemma norm_sPhase (M N : ℕ) (r s : Residues M N) : ‖sPhase M N r s‖=1 := by
  simp [sPhase,e,Complex.norm_exp]

end DirichletWeylBound.TernaryThetaRectangularVectorPhase
