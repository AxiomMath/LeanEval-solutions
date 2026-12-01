module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CarrierTransverseRapidMass

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory
open scoped ContDiff
namespace DirichletWeylBound.CarrierVerticalMassAdd
open AdmissibleShortTransverseGeometry

lemma transform_add {f g : Space → ℂ} (hf : Continuous f) (hg : Continuous g)
    (hfc : HasCompactSupport f) (hgc : HasCompactSupport g) (s : Fin 4 → ℂ) :
    CompactLogMellin.transform (fun z => f z+g z) s=
      CompactLogMellin.transform f s+CompactLogMellin.transform g s := by
  have hk : Continuous (fun z : Space => Complex.exp (-∑i,s i*(z i:ℂ))) :=
    Complex.continuous_exp.comp (MellinHolomorphy.continuous_direction s)
  unfold CompactLogMellin.transform
  simp_rw [mul_add]
  exact integral_add ((hk.mul hf).integrable_of_hasCompactSupport hfc.mul_left)
    ((hk.mul hg).integrable_of_hasCompactSupport hgc.mul_left)

/-- Actual degree-four vertical masses are subadditive under addition of smooth compact densities. -/
lemma mass_add {f g : Space → ℂ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hfc : HasCompactSupport f) (hgc : HasCompactSupport g) (ρ : Fin 4 → ℝ)
    (hfi : Integrable (fun t : Space => (1+‖ProductMellin.verticalLine ρ t‖)^4*‖CompactLogMellin.transform f (ProductMellin.verticalLine ρ t)‖))
    (hgi : Integrable (fun t : Space => (1+‖ProductMellin.verticalLine ρ t‖)^4*‖CompactLogMellin.transform g (ProductMellin.verticalLine ρ t)‖)) :
    Integrable (fun t : Space => (1+‖ProductMellin.verticalLine ρ t‖)^4*‖CompactLogMellin.transform (fun z => f z+g z) (ProductMellin.verticalLine ρ t)‖) ∧
    (∫t : Space,(1+‖ProductMellin.verticalLine ρ t‖)^4*‖CompactLogMellin.transform (fun z => f z+g z) (ProductMellin.verticalLine ρ t)‖)≤
      (∫t : Space,(1+‖ProductMellin.verticalLine ρ t‖)^4*‖CompactLogMellin.transform f (ProductMellin.verticalLine ρ t)‖)+
      (∫t : Space,(1+‖ProductMellin.verticalLine ρ t‖)^4*‖CompactLogMellin.transform g (ProductMellin.verticalLine ρ t)‖) := by
  have hline : Continuous (ProductMellin.verticalLine ρ) := continuous_pi (fun i => continuous_const.add
    ((Complex.continuous_ofReal.comp (ProductMellin.contDiff_coordinate i).continuous).mul continuous_const))
  have hc : Continuous (fun t : Space => (1+‖ProductMellin.verticalLine ρ t‖)^4*
      ‖CompactLogMellin.transform (fun z => f z+g z) (ProductMellin.verticalLine ρ t)‖) :=
    ((continuous_const.add hline.norm).pow 4).mul
      (CarrierTransverseRapidMass.continuous_spectrum (hf.add hg) (hfc.add hgc) ρ).norm
  have hp (t : Space) : (1+‖ProductMellin.verticalLine ρ t‖)^4*
      ‖CompactLogMellin.transform (fun z => f z+g z) (ProductMellin.verticalLine ρ t)‖≤
      (1+‖ProductMellin.verticalLine ρ t‖)^4*‖CompactLogMellin.transform f (ProductMellin.verticalLine ρ t)‖+
        (1+‖ProductMellin.verticalLine ρ t‖)^4*‖CompactLogMellin.transform g (ProductMellin.verticalLine ρ t)‖ := by
    rw [transform_add hf.continuous hg.continuous hfc hgc,←mul_add]
    exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)
  have hi := (hfi.add hgi).mono' hc.aestronglyMeasurable (Filter.Eventually.of_forall (fun t => by
    rw [Real.norm_of_nonneg (by positivity)]
    exact hp t))
  exact ⟨hi,(integral_mono hi (hfi.add hgi) hp).trans_eq (integral_add hfi hgi)⟩

end DirichletWeylBound.CarrierVerticalMassAdd
