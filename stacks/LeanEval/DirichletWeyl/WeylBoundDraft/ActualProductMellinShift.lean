module

public import LeanEval.DirichletWeyl.WeylBoundDraft.ProductMellinShift
public import LeanEval.DirichletWeyl.WeylBoundDraft.HActualMellin

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.ActualProductMellinShift
open Complex Real MeasureTheory Set ProductMellin HOctantPoisson
open scoped Topology ContDiff

variable {q : ℕ} [NeZero q]

/-- The actual plus nonprincipal integrand is integrable on every line above one half. -/
theorem integrable_plus_nonprincipal (hq : q.IsCubeFree')
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) {T d : ℝ}
    (hT : 0 < T) (hd : 0 < d) (k : DyadicSeries.Scale) (e : Signs)
    {ψ : Space 4 → ℝ} (hψ : ContDiff ℝ ∞ ψ) {a b : Fin 4 → ℝ}
    (ha : ∀ i, 0 < a i) (hs : Function.support ψ ⊆ box a b)
    (σ : Fin 4 → ℝ) (hσ : ∀ i, 1/2 < σ i) :
    Integrable (fun t : Space 4 => verticalSpectrum (HActualMellin.plusWeight χ T d k e ψ) σ t *
      SignedHDual.nonprincipal χ (signProduct q e) (verticalLine σ t)) := by
  exact ProductMellinShift.integrable_integrand hq χ hχ (signProduct q e)
    (JointModulusMellin.contDiff_plusWeight χ hT hd k _ _ hψ ha hs) ha
    ((JointModulusMellin.support_plusWeight χ T d k _ _ ψ).trans hs) σ hσ

/-- Full four-variable contour invariance for the actual plus weight and its exact arithmetic sign. -/
theorem plus_nonprincipal_integral_eq (hq : q.IsCubeFree')
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) {T d : ℝ}
    (hT : 0 < T) (hd : 0 < d) (k : DyadicSeries.Scale) (e : Signs)
    {ψ : Space 4 → ℝ} (hψ : ContDiff ℝ ∞ ψ) {a b : Fin 4 → ℝ}
    (ha : ∀ i, 0 < a i) (hs : Function.support ψ ⊆ box a b)
    (σ τ : Fin 4 → ℝ) (hσ : ∀ i, 1/2 < σ i) (hτ : ∀ i, 1/2 < τ i) :
    (∫ t : Space 4, verticalSpectrum (HActualMellin.plusWeight χ T d k e ψ) σ t *
      SignedHDual.nonprincipal χ (signProduct q e) (verticalLine σ t)) =
    ∫ t : Space 4, verticalSpectrum (HActualMellin.plusWeight χ T d k e ψ) τ t *
      SignedHDual.nonprincipal χ (signProduct q e) (verticalLine τ t) := by
  exact ProductMellinShift.nonprincipal_integral_eq hq χ hχ (signProduct q e)
    (JointModulusMellin.contDiff_plusWeight χ hT hd k _ _ hψ ha hs) ha
    ((JointModulusMellin.support_plusWeight χ T d k _ _ ψ).trans hs) σ τ hσ hτ

/-- The actual initial-line principal integral is absolutely integrable. -/
theorem integrable_plus_principal (hq : q.IsCubeFree')
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) {T d : ℝ}
    (hT : 0 < T) (hd : 0 < d) (k : DyadicSeries.Scale) (e : Signs)
    {ψ : Space 4 → ℝ} (hψ : ContDiff ℝ ∞ ψ) {a b : Fin 4 → ℝ}
    (ha : ∀ i, 0 < a i) (hs : Function.support ψ ⊆ box a b)
    (σ : Fin 4 → ℝ) (hσ : ∀ i, 1 < σ i) :
    Integrable (fun t : Space 4 => verticalSpectrum (HActualMellin.plusWeight χ T d k e ψ) σ t *
      DualAllPrimes.principal χ (verticalLine σ t)) := by
  have ht := HActualMellin.integrable_plus_principal_nonprincipal χ hT hd k e hψ ha hs σ hσ
  have hn := integrable_plus_nonprincipal hq χ hχ hT hd k e hψ ha hs σ (fun i => by linarith [hσ i])
  convert ht.sub hn using 1
  funext t
  simp only [Pi.sub_apply,mul_add,add_sub_cancel_right]

/-- Actual sampled plus H terms equal the unchanged principal integral plus the shifted nonprincipal integral. -/
theorem plus_sum_eq_mixed_lines (hq : q.IsCubeFree')
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) {T d : ℝ}
    (hT : 0 < T) (hd : 0 < d) (k : DyadicSeries.Scale) (e : Signs)
    {ψ : Space 4 → ℝ} (hψ : ContDiff ℝ ∞ ψ) {a b : Fin 4 → ℝ}
    (ha : ∀ i, 0 < a i) (hs : Function.support ψ ⊆ box a b)
    (σ τ : Fin 4 → ℝ) (hσ : ∀ i, 1 < σ i) (hτ : ∀ i, 1/2 < τ i) :
    (∑' v : GlobalHSeries.Index, HActualMellin.sampledPlus χ T d k e ψ v) =
      ((2*π:ℝ)^4:ℂ)⁻¹ *
      ((∫ t : Space 4, verticalSpectrum (HActualMellin.plusWeight χ T d k e ψ) σ t * DualAllPrimes.principal χ (verticalLine σ t)) +
      (∫ t : Space 4, verticalSpectrum (HActualMellin.plusWeight χ T d k e ψ) τ t * SignedHDual.nonprincipal χ (signProduct q e) (verticalLine τ t))) := by
  rw [HActualMellin.plus_sum_eq_principal_nonprincipal χ hT hd k e hψ ha hs σ hσ]
  rw [← plus_nonprincipal_integral_eq hq χ hχ hT hd k e hψ ha hs σ τ (fun i => by linarith [hσ i]) hτ]
  congr 1
  simp_rw [mul_add]
  exact integral_add (integrable_plus_principal hq χ hχ hT hd k e hψ ha hs σ hσ)
    (integrable_plus_nonprincipal hq χ hχ hT hd k e hψ ha hs σ (fun i => by linarith [hσ i]))

/-- The actual minus nonprincipal integrand is integrable on every line above one half. -/
theorem integrable_minus_nonprincipal (hq : q.IsCubeFree')
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) {T d : ℝ}
    (hT : 0 < T) (hd : 0 < d) (k : DyadicSeries.Scale) (e : Signs)
    {ψ : Space 4 → ℝ} (hψ : ContDiff ℝ ∞ ψ) {a b : Fin 4 → ℝ}
    (ha : ∀ i, 0 < a i) (hs : Function.support ψ ⊆ box a b)
    (σ : Fin 4 → ℝ) (hσ : ∀ i, 1/2 < σ i) :
    Integrable (fun t : Space 4 => verticalSpectrum (HActualMellin.minusWeight χ T d k e ψ) σ t *
      SignedHDual.nonprincipal χ (-(signProduct q e)) (verticalLine σ t)) := by
  exact ProductMellinShift.integrable_integrand hq χ hχ (-(signProduct q e))
    (JointModulusMellin.contDiff_minusWeight χ hT hd k _ _ hψ ha hs) ha
    ((JointModulusMellin.support_minusWeight χ T d k _ _ ψ).trans hs) σ hσ

/-- Full four-variable contour invariance for the actual minus weight and its exact arithmetic sign. -/
theorem minus_nonprincipal_integral_eq (hq : q.IsCubeFree')
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) {T d : ℝ}
    (hT : 0 < T) (hd : 0 < d) (k : DyadicSeries.Scale) (e : Signs)
    {ψ : Space 4 → ℝ} (hψ : ContDiff ℝ ∞ ψ) {a b : Fin 4 → ℝ}
    (ha : ∀ i, 0 < a i) (hs : Function.support ψ ⊆ box a b)
    (σ τ : Fin 4 → ℝ) (hσ : ∀ i, 1/2 < σ i) (hτ : ∀ i, 1/2 < τ i) :
    (∫ t : Space 4, verticalSpectrum (HActualMellin.minusWeight χ T d k e ψ) σ t *
      SignedHDual.nonprincipal χ (-(signProduct q e)) (verticalLine σ t)) =
    ∫ t : Space 4, verticalSpectrum (HActualMellin.minusWeight χ T d k e ψ) τ t *
      SignedHDual.nonprincipal χ (-(signProduct q e)) (verticalLine τ t) := by
  exact ProductMellinShift.nonprincipal_integral_eq hq χ hχ (-(signProduct q e))
    (JointModulusMellin.contDiff_minusWeight χ hT hd k _ _ hψ ha hs) ha
    ((JointModulusMellin.support_minusWeight χ T d k _ _ ψ).trans hs) σ τ hσ hτ

/-- The actual initial-line principal integral is absolutely integrable. -/
theorem integrable_minus_principal (hq : q.IsCubeFree')
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) {T d : ℝ}
    (hT : 0 < T) (hd : 0 < d) (k : DyadicSeries.Scale) (e : Signs)
    {ψ : Space 4 → ℝ} (hψ : ContDiff ℝ ∞ ψ) {a b : Fin 4 → ℝ}
    (ha : ∀ i, 0 < a i) (hs : Function.support ψ ⊆ box a b)
    (σ : Fin 4 → ℝ) (hσ : ∀ i, 1 < σ i) :
    Integrable (fun t : Space 4 => verticalSpectrum (HActualMellin.minusWeight χ T d k e ψ) σ t *
      DualAllPrimes.principal χ (verticalLine σ t)) := by
  have ht := HActualMellin.integrable_minus_principal_nonprincipal χ hT hd k e hψ ha hs σ hσ
  have hn := integrable_minus_nonprincipal hq χ hχ hT hd k e hψ ha hs σ (fun i => by linarith [hσ i])
  convert ht.sub hn using 1
  funext t
  simp only [Pi.sub_apply,mul_add,add_sub_cancel_right]

/-- Actual sampled minus H terms equal the unchanged principal integral plus the shifted nonprincipal integral. -/
theorem minus_sum_eq_mixed_lines (hq : q.IsCubeFree')
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) {T d : ℝ}
    (hT : 0 < T) (hd : 0 < d) (k : DyadicSeries.Scale) (e : Signs)
    {ψ : Space 4 → ℝ} (hψ : ContDiff ℝ ∞ ψ) {a b : Fin 4 → ℝ}
    (ha : ∀ i, 0 < a i) (hs : Function.support ψ ⊆ box a b)
    (σ τ : Fin 4 → ℝ) (hσ : ∀ i, 1 < σ i) (hτ : ∀ i, 1/2 < τ i) :
    (∑' v : GlobalHSeries.Index, HActualMellin.sampledMinus χ T d k e ψ v) =
      ((2*π:ℝ)^4:ℂ)⁻¹ *
      ((∫ t : Space 4, verticalSpectrum (HActualMellin.minusWeight χ T d k e ψ) σ t * DualAllPrimes.principal χ (verticalLine σ t)) +
      (∫ t : Space 4, verticalSpectrum (HActualMellin.minusWeight χ T d k e ψ) τ t * SignedHDual.nonprincipal χ (-(signProduct q e)) (verticalLine τ t))) := by
  rw [HActualMellin.minus_sum_eq_principal_nonprincipal χ hT hd k e hψ ha hs σ hσ]
  rw [← minus_nonprincipal_integral_eq hq χ hχ hT hd k e hψ ha hs σ τ (fun i => by linarith [hσ i]) hτ]
  congr 1
  simp_rw [mul_add]
  exact integral_add (integrable_minus_principal hq χ hχ hT hd k e hψ ha hs σ hσ)
    (integrable_minus_nonprincipal hq χ hχ hT hd k e hψ ha hs σ (fun i => by linarith [hσ i]))

end DirichletWeylBound.ActualProductMellinShift
