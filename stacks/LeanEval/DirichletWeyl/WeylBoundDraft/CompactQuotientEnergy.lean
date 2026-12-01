module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CompactQuotientGreen
public import LeanEval.DirichletWeyl.WeylBoundDraft.LaplacianProduct

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.CompactQuotientEnergy
open HyperbolicQuotient CompactPoincareSeries CompactEuclideanGreen CompactQuotientGreen
open CompactHyperbolicGreen MobiusLaplacian LaplacianProduct MeasureTheory Complex
open scoped Topology ContDiff ComplexConjugate

def energyDensity (F : UpperHalfPlane → ℂ) (z : UpperHalfPlane) : ℝ :=
  z.im^2*(‖D (coord F) 1 z‖^2+‖D (coord F) I z‖^2)

def squareSeed (q : ℕ) (φ : ℂ → ℂ) (w : ℂ) : ℂ := φ w * conj (chart q φ w)

theorem squareSeed_support (q : ℕ) {φ : ℂ → ℂ} (hs : SeedSupport φ) :
    SeedSupport (squareSeed q φ) := support_pair hs _

theorem squareSeed_smooth (q : ℕ) {φ : ℂ → ℂ} (hs : SeedSupport φ) (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (squareSeed q φ) := smooth_pair hs hφ (contDiffOn_chart q hs hφ)

/-- The squared modulus is itself periodized from a true compact seed. -/
theorem series_squareSeed (q : ℕ) (φ : ℂ → ℂ) (z : UpperHalfPlane) :
    series q (squareSeed q φ) z = series q φ z * conj (series q φ z) := by
  unfold series squareSeed term
  simp only [chart, series, term, UpperHalfPlane.ofComplex_apply]
  change (∑' g : effectiveGamma0 q, φ (g • z : UpperHalfPlane) * conj (series q φ (g • z))) = _
  simp_rw [series_smul q φ]
  exact tsum_mul_right

theorem Delta_const (c : ℂ) (z : UpperHalfPlane) : Delta (fun _ => c) z = 0 := by
  have hD (d v : ℂ) : D (fun _ : ℂ => d) v = fun _ => 0 := by
    funext w
    change fderiv ℝ (fun _ : ℂ => d) w v = 0
    simp only [fderiv_fun_const, Pi.zero_apply, zero_apply]
  change hypLap (fun _ => c) z = 0
  simp only [hypLap, lap, hD, add_zero, neg_zero, mul_zero]

/-- An actual compact-seed Laplacian is integrable and has zero quotient integral. -/
theorem integral_Delta_series (q : ℕ) {φ : ℂ → ℂ} (hs : SeedSupport φ) (hφ : ContDiff ℝ ∞ φ) :
    IntegrableOn (Delta (series q φ)) (gamma0Domain q) ∧
    (∫ z in gamma0Domain q, Delta (series q φ) z) = 0 := by
  have h := weak_eigenidentity q hs hφ (F := fun _ => (1 : ℂ)) (ell := 0)
    contDiffOn_const (fun _ _ => rfl) (fun z => by rw [Delta_const, zero_mul])
  simpa only [map_one, mul_one, map_zero, zero_mul] using And.intro h.1 h.2.2

theorem Delta_squareSeed (q : ℕ) {φ : ℂ → ℂ} (hs : SeedSupport φ) (hφ : ContDiff ℝ ∞ φ)
    (z : UpperHalfPlane) :
    Delta (series q (squareSeed q φ)) z =
      Delta (series q φ) z*conj (series q φ z) + series q φ z*conj (Delta (series q φ) z) -
      2*(energyDensity (series q φ) z : ℂ) := by
  have he : coord (series q (squareSeed q φ)) =
      (fun w => coord (series q φ) w * conj (coord (series q φ) w)) := by
    funext w
    exact series_squareSeed q φ (UpperHalfPlane.ofComplex w)
  rw [Delta, he]
  have hC : ContDiffOn ℝ 2 (coord (series q φ)) upper :=
    contDiffOn_chart q hs (hφ.of_le (by simp))
  have h := hypLap_mul_star (f := coord (series q φ)) (hC.contDiffAt
    (upper_open.mem_nhds z.im_pos))
  simpa only [coord_coe, Delta, energyDensity, ofReal_mul, ofReal_pow, mul_assoc] using! h

/-- Exact quotient energy, including its integrability rather than a default-valued integral. -/
theorem energy (q : ℕ) {φ : ℂ → ℂ} (hs : SeedSupport φ) (hφ : ContDiff ℝ ∞ φ) :
    IntegrableOn (fun z => Delta (series q φ) z*conj (series q φ z)) (gamma0Domain q) ∧
    IntegrableOn (energyDensity (series q φ)) (gamma0Domain q) ∧
    (∫ z in gamma0Domain q, Delta (series q φ) z*conj (series q φ z)) =
      ((∫ z in gamma0Domain q, energyDensity (series q φ) z) : ℝ) := by
  have hG := CompactQuotientGreen.green q hs hs hφ hφ
  have hQ := integral_Delta_series q (squareSeed_support q hs) (squareSeed_smooth q hs hφ)
  let A := fun z => Delta (series q φ) z*conj (series q φ z)
  let B := fun z => series q φ z*conj (Delta (series q φ) z)
  let Q := Delta (series q (squareSeed q φ))
  have he : (fun z => (energyDensity (series q φ) z : ℂ)) = fun z => (A z+B z-Q z)/2 := by
    funext z
    have h := Delta_squareSeed q hs hφ z
    dsimp [A, B, Q]
    linear_combination h/2
  have hi : IntegrableOn (fun z => (energyDensity (series q φ) z : ℂ)) (gamma0Domain q) := by
    rw [he]
    exact ((hG.1.add hG.2.1).sub hQ.1).div_const 2
  have hAi : IntegrableOn A (gamma0Domain q) := hG.1
  have hBi : IntegrableOn B (gamma0Domain q) := hG.2.1
  have hAB : IntegrableOn (fun z => A z + B z) (gamma0Domain q) := hAi.add hBi
  have hQi : IntegrableOn Q (gamma0Domain q) := hQ.1
  refine ⟨hG.1, ?_, ?_⟩
  · simpa using! hi.re
  · have heq := congrArg (fun f : UpperHalfPlane → ℂ => ∫ z in gamma0Domain q, f z) he
    rw [integral_complex_ofReal, integral_div,
      integral_sub hAB hQi, integral_add hAi hBi] at heq
    change _ = ((∫ z in gamma0Domain q, A z)+(∫ z in gamma0Domain q, B z)-
      (∫ z in gamma0Domain q, Q z))/2 at heq
    change (∫ z in gamma0Domain q, A z) = _
    have hzero : (∫ z in gamma0Domain q, Q z) = 0 := hQ.2
    have hsym : (∫ z in gamma0Domain q, A z) = ∫ z in gamma0Domain q, B z := hG.2.2
    rw [hzero, ← hsym] at heq
    linear_combination -heq

theorem energy_nonnegative (q : ℕ) {φ : ℂ → ℂ} (hs : SeedSupport φ) (hφ : ContDiff ℝ ∞ φ) :
    (∫ z in gamma0Domain q, Delta (series q φ) z*conj (series q φ z)).im = 0 ∧
    0 ≤ (∫ z in gamma0Domain q, Delta (series q φ) z*conj (series q φ z)).re := by
  rw [(energy q hs hφ).2.2]
  simp only [ofReal_im, ofReal_re, true_and]
  apply integral_nonneg
  intro z
  exact mul_nonneg (sq_nonneg _) (add_nonneg (sq_nonneg _) (sq_nonneg _))

end DirichletWeylBound.CompactQuotientEnergy
