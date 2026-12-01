module

public import LeanEval.DirichletWeyl.WeylBoundDraft.PhaseSeparatedDual
public import LeanEval.DirichletWeyl.WeylBoundDraft.ActualProductMellinShift

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.ActualPhaseSeparatedDual
open Complex Real MeasureTheory Set ProductMellin HOctantPoisson
open scoped ContDiff

/-- Exact cubic-phase normalization, including the complementary modulus coordinate. -/
lemma phase_eq_cubic (q : ℕ) (η : ℝ) (x : Space 4) :
    CubicPhaseMellin.phase (2*π*η/(q:ℝ)) x = JointModulusMellin.cubicPhase q η x := by
  simp only [CubicPhaseMellin.phase,CubicPhaseMellin.ratio,JointModulusMellin.cubicPhase]
  congr 1
  push_cast
  ring

variable {q : ℕ} [NeZero q]

/-- The actual plus Fourier profile with its genuine real cutoff, before the cubic phase. -/
def barePlus (χ : DirichletCharacter ℂ q) (T d : ℝ) (k : DyadicSeries.Scale)
    (e : Signs) (ψ : Space 4 → ℝ) (x : Space 4) : ℂ :=
  (ψ x : ℂ)*JointModulusFourier.fourPlus χ T d k (HActualMellin.realSigns e) x

lemma contDiff_barePlus (χ : DirichletCharacter ℂ q) {T d : ℝ} (hT : 0 < T) (hd : 0 < d)
    (k : DyadicSeries.Scale) (e : Signs) {ψ : Space 4 → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    {a b : Fin 4 → ℝ} (ha : ∀ i, 0 < a i) (hs : Function.support ψ ⊆ box a b) :
    ContDiff ℝ ∞ (barePlus χ T d k e ψ) :=
  JointModulusMellin.contDiff_cutoff_mul hψ ha hs (JointModulusFourier.contDiffOn_fourPlus χ hT hd k _)

omit [NeZero q] in
lemma support_barePlus (χ : DirichletCharacter ℂ q) (T d : ℝ) (k : DyadicSeries.Scale)
    (e : Signs) (ψ : Space 4 → ℝ) : Function.support (barePlus χ T d k e ψ) ⊆ Function.support ψ := by
  intro x hx h0
  exact hx (by simp [barePlus,h0])

omit [NeZero q] in
lemma plusWeight_eq (χ : DirichletCharacter ℂ q) (T d : ℝ) (k : DyadicSeries.Scale)
    (e : Signs) (ψ : Space 4 → ℝ) :
    HActualMellin.plusWeight χ T d k e ψ = fun x =>
      CubicPhaseMellin.phase (2*π*(HActualMellin.phaseSign e)/(q:ℝ)) x*barePlus χ T d k e ψ x := by
  funext x
  rw [phase_eq_cubic]
  simp only [HActualMellin.plusWeight,JointModulusMellin.plusWeight,barePlus]
  ring

/-- The actual plus five-dimensional separated expression is absolutely convergent. -/
theorem integrable_plus (hq : q.IsCubeFree') (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    {T d : ℝ} (hT : 0 < T) (hd : 0 < d) (k : DyadicSeries.Scale) (e : Signs)
    {ψ : Space 4 → ℝ} (hψ : ContDiff ℝ ∞ ψ) {a b : Fin 4 → ℝ}
    (ha : ∀ i, 0 < a i) (hs : Function.support ψ ⊆ box a b)
    {η : ℝ → ℂ} {l r : ℝ} (hη : ContDiff ℝ ∞ η) (hl : 0 < l)
    (hηs : Function.support η ⊆ Icc l r) (σ : Fin 4 → ℝ) (hσ : ∀ i, 1/2 < σ i) :
    Integrable (fun p : ℝ × Space 4 =>
      OneDimensionalMellin.spectrum (CubicPhaseMellin.phaseProfile η (2*π*(HActualMellin.phaseSign e)/(q:ℝ))) (-p.1)*
        verticalSpectrum (barePlus χ T d k e ψ) σ p.2*
          SignedHDual.nonprincipal χ (signProduct q e) (DualLProduct.verticalSlice σ p.2.ofLp p.1)) :=
  PhaseSeparatedDual.integrable_nonprincipal hq χ hχ _ (contDiff_barePlus χ hT hd k e hψ ha hs) ha
    ((support_barePlus χ T d k e ψ).trans hs) (CubicPhaseMellin.contDiff_phaseProfile hη _) hl
    ((CubicPhaseMellin.support_phaseProfile η _).trans hηs) σ hσ

/-- Exact phase separation of the genuine plus nonprincipal integral, including its arithmetic sign. -/
theorem plus_integral_eq (hq : q.IsCubeFree') (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    {T d : ℝ} (hT : 0 < T) (hd : 0 < d) (k : DyadicSeries.Scale) (e : Signs)
    {ψ : Space 4 → ℝ} (hψ : ContDiff ℝ ∞ ψ) {a b : Fin 4 → ℝ}
    (ha : ∀ i, 0 < a i) (hs : Function.support ψ ⊆ box a b)
    {η : ℝ → ℂ} {l r : ℝ} (hη : ContDiff ℝ ∞ η) (hl : 0 < l)
    (hηs : Function.support η ⊆ Icc l r)
    (hηone : ∀ x ∈ Function.support ψ, η (CubicPhaseMellin.ratio x) = 1)
    (σ : Fin 4 → ℝ) (hσ : ∀ i, 1/2 < σ i) :
    (∫ v : Space 4, verticalSpectrum (HActualMellin.plusWeight χ T d k e ψ) σ v*
      SignedHDual.nonprincipal χ (signProduct q e) (verticalLine σ v)) =
      (2*π : ℂ)⁻¹ * ∫ u : Space 4, verticalSpectrum (barePlus χ T d k e ψ) σ u*
        ∫ t : ℝ, OneDimensionalMellin.spectrum
          (CubicPhaseMellin.phaseProfile η (2*π*(HActualMellin.phaseSign e)/(q:ℝ))) (-t)*
          SignedHDual.nonprincipal χ (signProduct q e) (DualLProduct.verticalSlice σ u.ofLp t) := by
  rw [plusWeight_eq]
  exact PhaseSeparatedDual.nonprincipal_phase_identity hq χ hχ _ (contDiff_barePlus χ hT hd k e hψ ha hs) ha
    ((support_barePlus χ T d k e ψ).trans hs) hη hl hηs
    (fun x hx => hηone x (support_barePlus χ T d k e ψ hx)) _ σ hσ

/-- The actual minus Fourier profile with its genuine real cutoff, before the cubic phase. -/
def bareMinus (χ : DirichletCharacter ℂ q) (T d : ℝ) (k : DyadicSeries.Scale)
    (e : Signs) (ψ : Space 4 → ℝ) (x : Space 4) : ℂ :=
  (ψ x : ℂ)*JointModulusFourier.fourMinus χ T d k (HActualMellin.realSigns e) x

lemma contDiff_bareMinus (χ : DirichletCharacter ℂ q) {T d : ℝ} (hT : 0 < T) (hd : 0 < d)
    (k : DyadicSeries.Scale) (e : Signs) {ψ : Space 4 → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    {a b : Fin 4 → ℝ} (ha : ∀ i, 0 < a i) (hs : Function.support ψ ⊆ box a b) :
    ContDiff ℝ ∞ (bareMinus χ T d k e ψ) :=
  JointModulusMellin.contDiff_cutoff_mul hψ ha hs (JointModulusFourier.contDiffOn_fourMinus χ hT hd k _)

omit [NeZero q] in
lemma support_bareMinus (χ : DirichletCharacter ℂ q) (T d : ℝ) (k : DyadicSeries.Scale)
    (e : Signs) (ψ : Space 4 → ℝ) : Function.support (bareMinus χ T d k e ψ) ⊆ Function.support ψ := by
  intro x hx h0
  exact hx (by simp [bareMinus,h0])

omit [NeZero q] in
lemma minusWeight_eq (χ : DirichletCharacter ℂ q) (T d : ℝ) (k : DyadicSeries.Scale)
    (e : Signs) (ψ : Space 4 → ℝ) :
    HActualMellin.minusWeight χ T d k e ψ = fun x =>
      CubicPhaseMellin.phase (2*π*(-HActualMellin.phaseSign e)/(q:ℝ)) x*bareMinus χ T d k e ψ x := by
  funext x
  rw [phase_eq_cubic]
  simp only [HActualMellin.minusWeight,JointModulusMellin.minusWeight,bareMinus]
  ring

/-- The actual minus five-dimensional separated expression is absolutely convergent. -/
theorem integrable_minus (hq : q.IsCubeFree') (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    {T d : ℝ} (hT : 0 < T) (hd : 0 < d) (k : DyadicSeries.Scale) (e : Signs)
    {ψ : Space 4 → ℝ} (hψ : ContDiff ℝ ∞ ψ) {a b : Fin 4 → ℝ}
    (ha : ∀ i, 0 < a i) (hs : Function.support ψ ⊆ box a b)
    {η : ℝ → ℂ} {l r : ℝ} (hη : ContDiff ℝ ∞ η) (hl : 0 < l)
    (hηs : Function.support η ⊆ Icc l r) (σ : Fin 4 → ℝ) (hσ : ∀ i, 1/2 < σ i) :
    Integrable (fun p : ℝ × Space 4 =>
      OneDimensionalMellin.spectrum (CubicPhaseMellin.phaseProfile η (2*π*(-HActualMellin.phaseSign e)/(q:ℝ))) (-p.1)*
        verticalSpectrum (bareMinus χ T d k e ψ) σ p.2*
          SignedHDual.nonprincipal χ (-(signProduct q e)) (DualLProduct.verticalSlice σ p.2.ofLp p.1)) :=
  PhaseSeparatedDual.integrable_nonprincipal hq χ hχ _ (contDiff_bareMinus χ hT hd k e hψ ha hs) ha
    ((support_bareMinus χ T d k e ψ).trans hs) (CubicPhaseMellin.contDiff_phaseProfile hη _) hl
    ((CubicPhaseMellin.support_phaseProfile η _).trans hηs) σ hσ

/-- Exact phase separation of the genuine minus nonprincipal integral, including its arithmetic sign. -/
theorem minus_integral_eq (hq : q.IsCubeFree') (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    {T d : ℝ} (hT : 0 < T) (hd : 0 < d) (k : DyadicSeries.Scale) (e : Signs)
    {ψ : Space 4 → ℝ} (hψ : ContDiff ℝ ∞ ψ) {a b : Fin 4 → ℝ}
    (ha : ∀ i, 0 < a i) (hs : Function.support ψ ⊆ box a b)
    {η : ℝ → ℂ} {l r : ℝ} (hη : ContDiff ℝ ∞ η) (hl : 0 < l)
    (hηs : Function.support η ⊆ Icc l r)
    (hηone : ∀ x ∈ Function.support ψ, η (CubicPhaseMellin.ratio x) = 1)
    (σ : Fin 4 → ℝ) (hσ : ∀ i, 1/2 < σ i) :
    (∫ v : Space 4, verticalSpectrum (HActualMellin.minusWeight χ T d k e ψ) σ v*
      SignedHDual.nonprincipal χ (-(signProduct q e)) (verticalLine σ v)) =
      (2*π : ℂ)⁻¹ * ∫ u : Space 4, verticalSpectrum (bareMinus χ T d k e ψ) σ u*
        ∫ t : ℝ, OneDimensionalMellin.spectrum
          (CubicPhaseMellin.phaseProfile η (2*π*(-HActualMellin.phaseSign e)/(q:ℝ))) (-t)*
          SignedHDual.nonprincipal χ (-(signProduct q e)) (DualLProduct.verticalSlice σ u.ofLp t) := by
  rw [minusWeight_eq]
  exact PhaseSeparatedDual.nonprincipal_phase_identity hq χ hχ _ (contDiff_bareMinus χ hT hd k e hψ ha hs) ha
    ((support_bareMinus χ T d k e ψ).trans hs) hη hl hηs
    (fun x hx => hηone x (support_bareMinus χ T d k e ψ hx)) _ σ hσ

/-- The original sampled plus H sum, with unchanged principal contribution and exact separated nonprincipal normalization. -/
theorem plus_sum_eq (hq : q.IsCubeFree') (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    {T d : ℝ} (hT : 0 < T) (hd : 0 < d) (k : DyadicSeries.Scale) (e : Signs)
    {ψ : Space 4 → ℝ} (hψ : ContDiff ℝ ∞ ψ) {a b : Fin 4 → ℝ}
    (ha : ∀ i, 0 < a i) (hs : Function.support ψ ⊆ box a b)
    {η : ℝ → ℂ} {l r : ℝ} (hη : ContDiff ℝ ∞ η) (hl : 0 < l)
    (hηs : Function.support η ⊆ Icc l r)
    (hηone : ∀ x ∈ Function.support ψ, η (CubicPhaseMellin.ratio x) = 1)
    (σ τ : Fin 4 → ℝ) (hσ : ∀ i, 1 < σ i) (hτ : ∀ i, 1/2 < τ i) :
    (∑' v : GlobalHSeries.Index, HActualMellin.sampledPlus χ T d k e ψ v) =
      ((2*π:ℝ)^4:ℂ)⁻¹ *
        (∫ v : Space 4, verticalSpectrum (HActualMellin.plusWeight χ T d k e ψ) σ v*
          DualAllPrimes.principal χ (verticalLine σ v)) +
      ((2*π:ℝ)^5:ℂ)⁻¹ * ∫ u : Space 4, verticalSpectrum (barePlus χ T d k e ψ) τ u*
        ∫ t : ℝ, OneDimensionalMellin.spectrum
          (CubicPhaseMellin.phaseProfile η (2*π*(HActualMellin.phaseSign e)/(q:ℝ))) (-t)*
          SignedHDual.nonprincipal χ (signProduct q e) (DualLProduct.verticalSlice τ u.ofLp t) := by
  rw [ActualProductMellinShift.plus_sum_eq_mixed_lines hq χ hχ hT hd k e hψ ha hs σ τ hσ hτ,
    plus_integral_eq hq χ hχ hT hd k e hψ ha hs hη hl hηs hηone τ hτ]
  push_cast
  ring

/-- The original sampled minus H sum, with unchanged principal contribution and exact separated nonprincipal normalization. -/
theorem minus_sum_eq (hq : q.IsCubeFree') (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    {T d : ℝ} (hT : 0 < T) (hd : 0 < d) (k : DyadicSeries.Scale) (e : Signs)
    {ψ : Space 4 → ℝ} (hψ : ContDiff ℝ ∞ ψ) {a b : Fin 4 → ℝ}
    (ha : ∀ i, 0 < a i) (hs : Function.support ψ ⊆ box a b)
    {η : ℝ → ℂ} {l r : ℝ} (hη : ContDiff ℝ ∞ η) (hl : 0 < l)
    (hηs : Function.support η ⊆ Icc l r)
    (hηone : ∀ x ∈ Function.support ψ, η (CubicPhaseMellin.ratio x) = 1)
    (σ τ : Fin 4 → ℝ) (hσ : ∀ i, 1 < σ i) (hτ : ∀ i, 1/2 < τ i) :
    (∑' v : GlobalHSeries.Index, HActualMellin.sampledMinus χ T d k e ψ v) =
      ((2*π:ℝ)^4:ℂ)⁻¹ *
        (∫ v : Space 4, verticalSpectrum (HActualMellin.minusWeight χ T d k e ψ) σ v*
          DualAllPrimes.principal χ (verticalLine σ v)) +
      ((2*π:ℝ)^5:ℂ)⁻¹ * ∫ u : Space 4, verticalSpectrum (bareMinus χ T d k e ψ) τ u*
        ∫ t : ℝ, OneDimensionalMellin.spectrum
          (CubicPhaseMellin.phaseProfile η (2*π*(-HActualMellin.phaseSign e)/(q:ℝ))) (-t)*
          SignedHDual.nonprincipal χ (-(signProduct q e)) (DualLProduct.verticalSlice τ u.ofLp t) := by
  rw [ActualProductMellinShift.minus_sum_eq_mixed_lines hq χ hχ hT hd k e hψ ha hs σ τ hσ hτ,
    minus_integral_eq hq χ hχ hT hd k e hψ ha hs hη hl hηs hηone τ hτ]
  push_cast
  ring

end DirichletWeylBound.ActualPhaseSeparatedDual
