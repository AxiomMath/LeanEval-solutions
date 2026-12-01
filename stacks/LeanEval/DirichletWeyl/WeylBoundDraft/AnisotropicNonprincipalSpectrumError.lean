module

public import LeanEval.DirichletWeyl.WeylBoundDraft.UniformHConductorGrowth
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortAnisotropic
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortOuterMass

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AnisotropicNonprincipalSpectrumError
open Complex Real MeasureTheory ProductMellin AnisotropicHMellin HOctantPoisson

/-- The actual transverse spectrum remainder carries degree-four weight;
no amplitude approximation estimate is built into this definition. -/
def weight (σ : Fin 4 → ℝ) (R : Space → ℂ) (t : Space) : ℝ :=
  (1 + ‖verticalLine σ t‖)^4 * ‖R t‖

/-- Uniform control of the genuine nonprincipal spectrum error by its actual
weighted mass. This is a coarse polynomial conductor cost, for rapid errors. -/
theorem exists_bound {A : ℝ} (hA : 2 ≤ A) (hprime : PrimeFieldCharacterSumBound A)
    (a ε : ℝ) (ha : 1/2 < a) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q], q.IsCubeFree' →
      ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive → ∀ (w : (ZMod q)ˣ)
      (σ : Fin 4 → ℝ), (∀ i, a ≤ σ i) → ∀ R : Space → ℂ,
      Integrable (weight σ R) →
      ‖AnisotropicProfileError.error χ w R σ‖ ≤
        C * (q : ℝ)^(11/2+ε) * ∫ t : Space, weight σ R t := by
  obtain ⟨C, hC, hb⟩ := UniformHConductorGrowth.exists_bound hA hprime a ε ha hε
  refine ⟨C / (2*π)^4, by positivity, ?_⟩
  intro q inst hq χ hχ w σ hσ R hi
  have hp (t : Space) :
      ‖R t * SignedHDual.nonprincipal χ w (verticalLine σ t)‖ ≤
        C * (q : ℝ)^(11/2+ε) * weight σ R t := by
    have h := hb q hq χ hχ w (verticalLine σ t) (by simpa only [verticalLine, ofReal_re, add_re, mul_re, I_re, I_im, ofReal_im, zero_mul, mul_zero, sub_zero, add_zero] using hσ)
    have hn : ‖verticalLine σ t‖^4 ≤ (1 + ‖verticalLine σ t‖)^4 := by gcongr; linarith
    rw [norm_mul]
    calc
      _ ≤ ‖R t‖ * (C * (q : ℝ)^(11/2+ε) * ‖verticalLine σ t‖^4) :=
        mul_le_mul_of_nonneg_left h (norm_nonneg _)
      _ ≤ ‖R t‖ * (C * (q : ℝ)^(11/2+ε) * (1 + ‖verticalLine σ t‖)^4) := by
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hn (by positivity)) (norm_nonneg _)
      _ = _ := by unfold weight; ring
  have hn := norm_integral_le_of_norm_le (hi.const_mul (C * (q : ℝ)^(11/2+ε)))
    (Filter.Eventually.of_forall hp)
  rw [integral_const_mul] at hn
  calc
    _ = ((2*π)^4)⁻¹ * ‖∫ t : Space, R t * SignedHDual.nonprincipal χ w (verticalLine σ t)‖ := by
      simp only [AnisotropicProfileError.error, norm_mul, norm_inv, norm_pow, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos Real.pi_pos, abs_of_pos (show (0 : ℝ) < 2 by norm_num)]
    _ ≤ ((2*π)^4)⁻¹ * (C * (q : ℝ)^(11/2+ε) * ∫ t : Space, weight σ R t) :=
      mul_le_mul_of_nonneg_left hn (by positivity)
    _ = _ := by ring

/-- The literal finite d/dyadic/octant error family, preserving the original
profile remainders rather than replacing them by an estimated object. -/
theorem exists_family_bound {A : ℝ} (hA : 2 ≤ A) (hprime : PrimeFieldCharacterSumBound A)
    (a ε : ℝ) (ha : 1/2 < a) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q], q.IsCubeFree' →
      ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive → ∀ (b : Bool) (T : ℝ)
      (σ : Fin 4 → ℝ), (∀ i, a ≤ σ i) →
      ∀ R : DyadicTailSummation.Index → Signs → Space → ℂ,
      (∀ v ∈ AdmissibleShortDyadicWindow.good ((q : ℝ)*T), ∀ e, Integrable (weight σ (R v e))) →
      ‖AdmissibleShortAnisotropic.amplitudeError χ b T R σ‖ ≤
        C * (q : ℝ)^(11/2+ε) *
          ∑ v ∈ AdmissibleShortDyadicWindow.good ((q : ℝ)*T), ∑ e : Signs,
            ∫ t : Space, weight σ (R v e) t := by
  obtain ⟨C, hC, hb⟩ := exists_bound hA hprime a ε ha hε
  refine ⟨C, hC, ?_⟩
  intro q inst hq χ hχ b T σ hσ R hi
  unfold AdmissibleShortAnisotropic.amplitudeError
  calc
    _ ≤ ∑ v ∈ AdmissibleShortDyadicWindow.good ((q : ℝ)*T), ∑ e : Signs,
        ‖AnisotropicProfileError.error χ (AdmissibleShortHProfile.twist q b e) (R v e) σ‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum (fun v _ => norm_sum_le _ _))
    _ ≤ ∑ v ∈ AdmissibleShortDyadicWindow.good ((q : ℝ)*T), ∑ e : Signs,
        C * (q : ℝ)^(11/2+ε) * ∫ t : Space, weight σ (R v e) t :=
      Finset.sum_le_sum (fun v hv => Finset.sum_le_sum (fun e _ => hb q hq χ hχ _ σ hσ _ (hi v hv e)))
    _ = _ := by simp only [Finset.mul_sum]

end DirichletWeylBound.AnisotropicNonprincipalSpectrumError
