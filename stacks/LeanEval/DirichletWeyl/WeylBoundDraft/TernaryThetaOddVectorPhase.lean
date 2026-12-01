module

public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaOddVectorTranslation

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.TernaryThetaOddVectorPhase
open TernaryThetaPolar TernaryThetaOddDual TernaryThetaOddDiscriminant TernaryThetaOddCosetArithmetic
open TernaryThetaOddVectorKernel TernaryThetaCosetTranslation

lemma polar_realParameter (N : ℕ) (v w : Fin 3→ℤ) :
    polar (realParameter N v) (realParameter N w)=((polar (parameter N v) (parameter N w):ℚ):ℝ) := by
  simp [realParameter,polar]

/-- Exact positive Fourier synthesis matrix on the genuine discriminant group. -/
def sPhase (N : ℕ) (r s : Residues N) : ℂ :=
  e (polar (realParameter N (representative N r)) (realParameter N (representative N s)))

lemma sPhase_residue (N : ℕ) [NeZero N] (r : Residues N) (v : Fin 3→ℤ) :
    e (polar (realParameter N (representative N r)) (realParameter N v))=sPhase N r (residue N v) := by
  apply e_eq_of_integral_sub
  rw [polar_realParameter,polar_realParameter]
  obtain ⟨m,hm⟩ := polar_residue_integral N (representative N r) (representative N r)
    v (representative N (residue N v)) rfl (residue_representative N (residue N v)).symm
  exact ⟨m,by exact_mod_cast hm⟩

lemma sPhase_formula (N : ℕ) (r s : Residues N) :
    sPhase N r s=e ((representative N r 0:ℝ)*(representative N s 0:ℝ)/18+
      ((representative N r 1:ℝ)*(representative N s 2:ℝ)+
      (representative N r 2:ℝ)*(representative N s 1:ℝ))/(N:ℝ)) := by
  rw [sPhase,polar_realParameter,polar_parameter]
  push_cast
  rfl

lemma norm_sPhase (N : ℕ) (r s : Residues N) : ‖sPhase N r s‖=1 := by
  simp [sPhase,e,Complex.norm_exp]

end DirichletWeylBound.TernaryThetaOddVectorPhase
