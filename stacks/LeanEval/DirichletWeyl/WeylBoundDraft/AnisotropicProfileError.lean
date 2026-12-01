module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AnisotropicProfileConsumer

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AnisotropicProfileError
open Complex Real MeasureTheory Set ProductMellin AnisotropicHMellin

/-- The unestimated actual spectral remainder is retained as a named contribution. -/
def error {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (w : (ZMod q)ˣ)
    (R : Space → ℂ) (σ : Fin 4 → ℝ) : ℂ :=
  ((2*π:ℝ)^4:ℂ)⁻¹*∫t : Space,R t*SignedHDual.nonprincipal χ w (verticalLine σ t)

/-- An actual profile spectrum may have a remainder; the exact consumer keeps it, and derives
its integrability from the true profile and anisotropic main term. -/
theorem profile_eq_dual_add_error {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (w : (ZMod q)ˣ)
    (P : Space → ℂ) (R : Space → ℂ) (L : Fin 4 → ℝ) (F : Amplitude) (σ : Fin 4 → ℝ) (V U : ℝ)
    (hrep : ∀t,verticalSpectrum P σ t=AnisotropicShear.spectrum (kernel q L F σ) V U t+R t)
    (hP : Integrable (fun t : Space => verticalSpectrum P σ t*SignedHDual.nonprincipal χ w (verticalLine σ t)))
    (hi : Integrable (fun p : Space×ℝ => kernel q L F σ p.1 p.2*
      SignedHDual.nonprincipal χ w (shift σ p.1 p.2)) (AnisotropicHExchange.measure U)) :
    ((2*π:ℝ)^4:ℂ)⁻¹*(∫t : Space,verticalSpectrum P σ t*
      SignedHDual.nonprincipal χ w (verticalLine σ t))=
        AnisotropicDualIntegral.dual χ w L F σ V U+error χ w R σ := by
  have hs (t : Space) (y : ℝ) : verticalLine σ (PhaseIntegralShear.translate t y)=shift σ t y :=
    (PhaseSeparatedDual.shift_verticalLine σ t y).symm
  have hK := AnisotropicShear.integrable_spectrum (kernel q L F σ)
    (fun t => SignedHDual.nonprincipal χ w (verticalLine σ t)) V U (by simpa only [hs] using hi)
  have hR : Integrable (fun t : Space => R t*SignedHDual.nonprincipal χ w (verticalLine σ t)) := by
    convert hP.sub hK using 1
    funext t
    simp only [Pi.sub_apply]
    rw [hrep]
    ring
  have he := AnisotropicShear.integral_spectrum (kernel q L F σ)
    (fun t => SignedHDual.nonprincipal χ w (verticalLine σ t)) V U (by simpa only [hs] using hi)
  simp_rw [hs] at he
  simp_rw [hrep,add_mul]
  rw [integral_add hK hR,he,error,AnisotropicDualIntegral.dual]
  ring

end DirichletWeylBound.AnisotropicProfileError
