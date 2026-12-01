module

public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaAffineSourceAction

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.TernaryThetaAffineSourcePhases
open Matrix CongruenceSubgroup TernaryTraceZero TernaryThetaPolar TernaryThetaInvariant
open TernaryThetaAffineCoordinates TernaryThetaRectangularDiscriminant
open TernaryThetaRectangularCosetArithmetic TernaryThetaRectangularVectorKernel
open TernaryThetaRectangularVectorPhase TernaryThetaRectangularVectorTranslation
open TernaryThetaRectangularVectorIsometry TernaryThetaCosetTranslation
open TernaryThetaAffineSourceDual TernaryThetaAffineSourceAction TernaryThetaSelectedDilation

lemma realParameter_add (M R : ℕ) (v w : Fin 3→ℤ) :
    realParameter M R (v+w)=realParameter M R v+realParameter M R w := by
  rw [realParameter_formula,realParameter_formula,realParameter_formula]
  funext i
  fin_cases i <;> simp [add_div]

lemma quadratic_action {N : ℕ} [NeZero N] (g : Gamma0 N) (v : Fin 3→ℤ) :
    quadratic (realParameter (width N) (period N) (action g v))=
      quadratic (realParameter (width N) (period N) v) := by
  rw [←quadratic_dilate]
  change quadratic (TernaryThetaAffineSourceDual.parameter N (action g v))=_
  rw [parameter_action,quadratic_conjugate,TernaryThetaAffineSourceDual.parameter,quadratic_dilate]

lemma polar_action {N : ℕ} [NeZero N] (g : Gamma0 N) (v w : Fin 3→ℤ) :
    polar (realParameter (width N) (period N) (action g v))
      (realParameter (width N) (period N) (action g w))=
    polar (realParameter (width N) (period N) v) (realParameter (width N) (period N) w) := by
  rw [←polarization,←realParameter_add,←action_add,quadratic_action,quadratic_action,
    quadratic_action,realParameter_add,polarization]

lemma sPhase_residues (M R : ℕ) [NeZero M] [NeZero R] (v w : Fin 3→ℤ) :
    e (polar (realParameter M R v) (realParameter M R w))=
      sPhase M R (residue M R v) (residue M R w) := by
  apply e_eq_of_integral_sub
  rw [polar_realParameter,polar_realParameter]
  obtain ⟨m,hm⟩ := polar_residue_integral M R v (representative M R (residue M R v))
    w (representative M R (residue M R w))
    (residue_representative M R _).symm (residue_representative M R _).symm
  exact ⟨m,by exact_mod_cast hm⟩

lemma tPhase_residue (M R : ℕ) [NeZero M] [NeZero R] (v : Fin 3→ℤ) :
    e (quadratic (realParameter M R v))=tPhase M R (residue M R v) := by
  apply e_eq_of_integral_sub
  rw [quadratic_realParameter,quadratic_realParameter]
  obtain ⟨m,hm⟩ := quadratic_residue_integral M R v (representative M R (residue M R v))
    (residue_representative M R _).symm
  exact ⟨m,by exact_mod_cast hm⟩

/-- Source conjugation is an isometry of the actual finite Fourier pairing. -/
lemma sPhase_act {N : ℕ} [NeZero N] (g : Gamma0 N)
    (r s : Residues (width N) (period N)) :
    sPhase (width N) (period N) (act g r) (act g s)=sPhase (width N) (period N) r s := by
  rw [act,act,←sPhase_residues,polar_action]
  rfl

lemma tPhase_act {N : ℕ} [NeZero N] (g : Gamma0 N) (r : Residues (width N) (period N)) :
    tPhase (width N) (period N) (act g r)=tPhase (width N) (period N) r := by
  rw [act,←tPhase_residue,quadratic_action]
  rfl

/-- Pullback by the actual source permutation on finite coefficient vectors. -/
def pull {N : ℕ} [NeZero N] (g : Gamma0 N) (U : Residues (width N) (period N)→ℂ) :
    Residues (width N) (period N)→ℂ := fun r=>U (act g r)

lemma transform_pull {N : ℕ} [NeZero N] (g : Gamma0 N) (U : Residues (width N) (period N)→ℂ) :
    transform (width N) (period N) (pull g U)=pull g (transform (width N) (period N) U) := by
  funext r
  unfold pull transform
  rw [←Equiv.sum_comp (perm g) (fun s=>sPhase (width N) (period N) (act g r) s*U s)]
  simp only [perm_apply,sPhase_act]

lemma T_pull {N : ℕ} [NeZero N] (g : Gamma0 N) (U : Residues (width N) (period N)→ℂ) :
    (fun r=>tPhase (width N) (period N) r*pull g U r)=
      pull g (fun r=>tPhase (width N) (period N) r*U r) := by
  funext r
  simp only [pull,tPhase_act]

end DirichletWeylBound.TernaryThetaAffineSourcePhases
