module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CompactQuotientEnergy

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.CompactQuotientEnergyCoordinates
open HyperbolicQuotient CompactPoincareSeries CompactEuclideanGreen CompactQuotientGreen
open CompactHyperbolicGreen CompactQuotientEnergy MeasureTheory Complex
open scoped ComplexConjugate ContDiff

def flatEnergy (F : UpperHalfPlane → ℂ) (w : ℂ) : ℝ :=
  ‖D (coord F) 1 w‖^2 + ‖D (coord F) I w‖^2

/-- Exact density cancellation on any measurable domain, in particular the existing Γ₀ domain. -/
theorem integral_height_sq_on (F : ℂ → ℂ) {s : Set UpperHalfPlane} (hs : MeasurableSet s) :
    (∫ z in s, (z.im : ℂ)^2 * F z) = ∫ w in UpperHalfPlane.coe '' s, F w := by
  rw [PoincareUnfolding.hyperbolic_setIntegral _ _ hs]
  apply setIntegral_congr_fun (UpperHalfPlane.measurableEmbedding_coe.measurableSet_image.mpr hs)
  rintro w ⟨z,hz,rfl⟩
  exact lift_height_sq F z.im_pos

theorem integrableOn_height_sq_iff (F : ℂ → ℂ) {s : Set UpperHalfPlane} (hs : MeasurableSet s) :
    IntegrableOn (fun z : UpperHalfPlane => (z.im : ℂ)^2 * F z) s ↔ IntegrableOn F (UpperHalfPlane.coe '' s) := by
  rw [PoincareUnfolding.hyperbolic_integrableOn_iff _ _ hs]
  have hm := UpperHalfPlane.measurableEmbedding_coe.measurableSet_image.mpr hs
  have he : ∀ w ∈ UpperHalfPlane.coe '' s,
      PoincareUnfolding.complexLift (fun z : UpperHalfPlane => (z.im : ℂ)^2 * F z) w = F w := by
    rintro w ⟨z,hz,rfl⟩
    exact lift_height_sq F z.im_pos
  exact ⟨fun h => h.congr_fun he hm, fun h => h.congr_fun (fun w hw => (he w hw).symm) hm⟩

/-- The requested literal dxdy energy equality, with both integrability statements. -/
theorem energy_dxdy (q : ℕ) {φ : ℂ → ℂ} (hs : SeedSupport φ) (hφ : ContDiff ℝ ∞ φ) :
    IntegrableOn (fun z => Delta (series q φ) z * conj (series q φ z)) (gamma0Domain q) ∧
    IntegrableOn (flatEnergy (series q φ)) (UpperHalfPlane.coe '' gamma0Domain q) ∧
    (∫ z in gamma0Domain q, Delta (series q φ) z * conj (series q φ z)) =
      ((∫ w in UpperHalfPlane.coe '' gamma0Domain q, flatEnergy (series q φ) w) : ℝ) := by
  have h := energy q hs hφ
  have hi : IntegrableOn (fun z : UpperHalfPlane => (z.im : ℂ)^2 * (flatEnergy (series q φ) z : ℂ))
      (gamma0Domain q) := by
    have hcomplex : IntegrableOn (fun z => (energyDensity (series q φ) z : ℂ)) (gamma0Domain q) :=
      Complex.ofRealCLM.integrable_comp h.2.1
    simpa only [energyDensity, flatEnergy, ofReal_mul, ofReal_pow] using! hcomplex
  have hj := (integrableOn_height_sq_iff (fun w => (flatEnergy (series q φ) w : ℂ))
    (measurableSet_gamma0Domain q)).mp hi
  refine ⟨h.1, ?_, ?_⟩
  · simpa using! hj.re
  · rw [h.2.2, ← integral_complex_ofReal, ← integral_complex_ofReal]
    have he := integral_height_sq_on (fun w => (flatEnergy (series q φ) w : ℂ))
      (measurableSet_gamma0Domain q)
    simpa only [energyDensity, flatEnergy, ofReal_mul, ofReal_pow] using! he

end DirichletWeylBound.CompactQuotientEnergyCoordinates
