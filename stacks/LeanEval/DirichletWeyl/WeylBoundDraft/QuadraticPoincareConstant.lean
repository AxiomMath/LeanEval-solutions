module

public import LeanEval.DirichletWeyl.WeylBoundDraft.QuadraticConstantPairing
public import LeanEval.DirichletWeyl.WeylBoundDraft.QuadraticConstantProjection
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalFricke
public import LeanEval.DirichletWeyl.WeylBoundDraft.PoincareFourier

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.QuadraticPoincareConstant
open Complex MeasureTheory Set HyperbolicQuotient CompactQuotientL2 PoincareUnfolding
open QuadraticConstantVector
open scoped ComplexConjugate
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ^ 2 = 1)

include hχ in
/-- Positive or negative nonzero Fourier modes are orthogonal to the actual constant form. -/
theorem inner_poincare {n : ℤ} (hn : n ≠ 0)
    (φ : ℝ → ℂ) (hφ : Continuous φ) {a b : ℝ} (ha : 0 < a)
    (hs : Function.support φ ⊆ Icc a b) :
    inner ℂ (oneVector q) (PoincareDomainL2.value χ n φ hφ ha hs) = 0 := by
  rw [L2.inner_def]
  calc
    _ = ∫ z in gamma0Domain q, PoincareSeries.series χ n φ z * conj (1:ℂ) := by
      apply integral_congr_ae
      filter_upwards [oneVector_ae q, PoincareDomainL2.value_ae χ n φ hφ ha hs] with z he hp
      rw [RCLike.inner_apply, he, hp]
    _ = ∫ y in Ioi (0:ℝ), ∫ x : ℝ in 0..1, coordinateSeedPair n φ (fun _ => 1) x y :=
      poincare_unfold_coordinates χ n φ (fun _ => 1)
        (QuadraticConstantPairing.constant_automorphic χ hχ)
        (seedPair_integrable_cuspStrip n φ (fun _ => 1) hφ continuous_const ha hs)
    _ = 0 := by
      have he : (∫ x : ℝ in 0..1,
          Complex.exp (2 * ((Real.pi:ℂ) * (I * ((n:ℂ) * (x:ℂ)))))) = 0 := by
        simpa only [PoincareFourier.phase, Complex.ofReal_mul, Complex.ofReal_intCast,
          mul_assoc, ite_eq_right hn] using PoincareFourier.integral_phase_int n
      simp only [coordinateSeedPair, map_one, mul_one]
      simp only [div_eq_mul_inv, mul_assoc,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const,
        he, mul_zero, zero_mul, integral_zero]
      

include hχ in
lemma inverse_quadratic : (χ⁻¹) ^ 2 = 1 := by
  rw [inv_pow, hχ, inv_one]

include hχ in
/-- The geometric Fricke pullback fixes the genuine constant quotient class. -/
theorem fricke_one : OriginalFricke.operator χ (oneVector q) = oneVector q := by
  have ht := (measurePreserving_smul (FrickeMatrix.W q) volume).quasiMeasurePreserving.ae_eq_comp (representative_one χ hχ)
  apply Lp.ext
  filter_upwards [OriginalFricke.value_ae χ (oneVector q), oneVector_ae q,
    ht.filter_mono (ae_mono Measure.restrict_le_self)] with z hv ho ht
  exact hv.trans (ht.trans ho.symm)

include hχ in
lemma inner_fricke (F : DomainL2 q) :
    inner ℂ (oneVector q) (OriginalFricke.operator χ F) = inner ℂ (oneVector q) F := by
  have h := OriginalFricke.inner_adjoint (χ⁻¹) (oneVector q) F
  simpa only [fricke_one (χ⁻¹) (inverse_quadratic χ hχ), inv_inv] using h.symm

lemma projection_eq_zero (F : DomainL2 q) (hF : inner ℂ (oneVector q) F = 0) :
    QuadraticConstantProjection.projection q F = 0 := by
  rw [QuadraticConstantProjection.projection, NormalizedConstantProjection.projection_apply,
    hF, zero_div, zero_smul]

lemma inner_projection_right (F G : DomainL2 q) (hF : inner ℂ (oneVector q) F = 0) :
    inner ℂ F (QuadraticConstantProjection.projection q G) = 0 := by
  rw [QuadraticConstantProjection.projection, NormalizedConstantProjection.projection_apply,
    inner_smul_right, ← inner_conj_symm F (oneVector q), hF, map_zero, mul_zero]

end DirichletWeylBound.QuadraticPoincareConstant
