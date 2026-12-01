module

public import LeanEval.DirichletWeyl.WeylBoundDraft.PrincipalResidueStrata
public import LeanEval.DirichletWeyl.WeylBoundDraft.CubicPhaseMellin
public import LeanEval.DirichletWeyl.WeylBoundDraft.PhaseIntegralShear

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.ResidueSpectralGeometry
open Complex Real Set ProductMellin PhaseIntegralShear PrincipalResidueStrata

lemma shift_verticalLine (σ : Fin 4 → ℝ) (v : Space 4) (t : ℝ) :
    CubicPhaseMellin.shift (verticalLine σ v) t = verticalLine σ (translate v t) := by
  ext i
  fin_cases i <;> simp [CubicPhaseMellin.shift,verticalLine,translate,direction] <;> ring

lemma abs_parameter_le {v : Space 4} {i : Fin 4} (hi : v i = 0) (t : ℝ) :
    |t| ≤ ‖translate v t‖ := by
  have h := PiLp.norm_apply_le (translate v t) i
  have he : |(translate v t) i| = |t| := by
    fin_cases i <;> simp_all [translate,direction]
  simpa only [Real.norm_eq_abs,he] using h

lemma original_norm_le {v : Space 4} {i : Fin 4} (hi : v i = 0) (t : ℝ) :
    1+‖v‖ ≤ (1+‖direction‖)*(1+‖translate v t‖) := by
  have he : v = translate v t+(-t) • direction := by simp [translate,neg_smul]
  have h := norm_add_le (translate v t) ((-t) • direction)
  rw [← he,norm_smul,Real.norm_eq_abs,abs_neg] at h
  have hp := abs_parameter_le hi t
  nlinarith [norm_nonneg direction]

lemma residue_parameter_le (S : Finset (Fin 4)) (hS : S.Nonempty) (y : Remaining S) (t : ℝ) :
    |t| ≤ ‖translate (imaginary S y) t‖ := by
  obtain ⟨i,hi⟩ := hS
  exact abs_parameter_le (i := i) (by simp [imaginary,hi]) t

lemma residue_norm_le (S : Finset (Fin 4)) (hS : S.Nonempty) (y : Remaining S) (t : ℝ) :
    1+‖y‖ ≤ (1+‖direction‖)*(1+‖translate (imaginary S y) t‖) := by
  obtain ⟨i,hi⟩ := hS
  calc
    _ ≤ 1+‖imaginary S y‖ := by linarith [norm_le_imaginary S y]
    _ ≤ _ := original_norm_le (v := imaginary S y) (i := i) (by simp [imaginary,hi]) t

lemma residue_ambient_norm_le (S : Finset (Fin 4)) (hS : S.Nonempty) (y : Remaining S) (t : ℝ) :
    1+‖imaginary S y‖ ≤ (1+‖direction‖)*(1+‖translate (imaginary S y) t‖) := by
  obtain ⟨i,hi⟩ := hS
  exact original_norm_le (v := imaginary S y) (i := i) (by simp [imaginary,hi]) t

end DirichletWeylBound.ResidueSpectralGeometry
