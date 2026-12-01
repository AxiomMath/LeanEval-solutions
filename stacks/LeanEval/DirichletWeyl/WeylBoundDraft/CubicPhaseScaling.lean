module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CubicPhaseMellin
public import LeanEval.DirichletWeyl.WeylBoundDraft.MellinScaling

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.CubicPhaseScaling
open Complex Real MeasureTheory Set ProductMellin

/-- The cubic ratio has precisely three numerator scales and one denominator scale. -/
def ratioScale (L : Fin 4 → ℝ) : ℝ := L 0*L 1*L 2/L 3

theorem ratioScale_pos {L : Fin 4 → ℝ} (hL : ∀ i, 0 < L i) : 0 < ratioScale L := by
  exact div_pos (mul_pos (mul_pos (hL 0) (hL 1)) (hL 2)) (hL 3)

theorem ratio_scalePoint (L : Fin 4 → ℝ) (x : Space 4) :
    CubicPhaseMellin.ratio (MellinScaling.scalePoint L x) = CubicPhaseMellin.ratio x/ratioScale L := by
  simp only [CubicPhaseMellin.ratio,MellinScaling.scalePoint,ratioScale]
  field_simp

/-- Exact pointwise phase scaling; the normalized phase parameter is P times the cubic scale ratio. -/
theorem phase_mul_dilate (L : Fin 4 → ℝ) (hL : ∀ i, 0 < L i) (P : ℝ) (G : Space 4 → ℂ) :
    (fun x => CubicPhaseMellin.phase P x*MellinScaling.dilate L G x) =
      MellinScaling.dilate L (fun x => CubicPhaseMellin.phase (P*ratioScale L) x*G x) := by
  funext x
  simp only [MellinScaling.dilate,CubicPhaseMellin.phase,ratio_scalePoint L]
  congr 2
  congr 1
  have hκ := (ratioScale_pos hL).ne'
  field_simp

theorem phaseProfile_dilate (κ P : ℝ) (hκ : 0 < κ) (η : ℝ → ℂ) :
    CubicPhaseMellin.phaseProfile (fun y => η (y/κ)) P =
      fun y => CubicPhaseMellin.phaseProfile η (P*κ) (y/κ) := by
  funext y
  simp only [CubicPhaseMellin.phaseProfile]
  congr 2
  congr 1
  field_simp

/-- Scalar Mellin dilation on real part zero is exactly norm preserving. -/
theorem norm_spectrum_dilate (κ : ℝ) (hκ : 0 < κ) (f : ℝ → ℂ) (t : ℝ) :
    ‖OneDimensionalMellin.spectrum (fun y => f (y/κ)) t‖ =
      ‖OneDimensionalMellin.spectrum f t‖ := by
  have he : OneDimensionalMellin.lift (fun y => f (y/κ)) =
      MellinScaling.dilate (fun _ : Fin 1 => κ) (OneDimensionalMellin.lift f) := by
    funext x
    rfl
  simp only [OneDimensionalMellin.spectrum,he]
  rw [MellinScaling.norm_vertical_dilate (fun _ => κ) (fun _ => hκ)]
  simp

theorem norm_phase_spectrum_dilate (κ P : ℝ) (hκ : 0 < κ) (η : ℝ → ℂ) (t : ℝ) :
    ‖OneDimensionalMellin.spectrum (CubicPhaseMellin.phaseProfile (fun y => η (y/κ)) P) t‖ =
      ‖OneDimensionalMellin.spectrum (CubicPhaseMellin.phaseProfile η (P*κ)) t‖ := by
  rw [phaseProfile_dilate κ P hκ,norm_spectrum_dilate κ hκ]

end DirichletWeylBound.CubicPhaseScaling
