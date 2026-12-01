module

public import LeanEval.DirichletWeyl.WeylBoundDraft.DyadicPoisson

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.NormalizedDyadicWeight

open Complex MeasureTheory Set CoupledPoissonWeight CoupledPoissonDomination
open DyadicPoisson CompactCoupledWeight MultidimensionalPoisson KloostermanPoisson
open scoped Topology ContDiff FourierTransform

/-- Positive extension used only to define the spatial square-root normalization off its support. -/
def point (n : DyadicSeries.Scale) (x : Space) : Space :=
  CoupledPoissonDomination.positivePoint (DyadicPoisson.cutoff n).lower x

def normalizer (n : DyadicSeries.Scale) (x : Space) : ℝ :=
  (Real.sqrt (point n x 0 * point n x 1 * point n x 2))⁻¹

theorem point_pos (n : DyadicSeries.Scale) (x : Space) (i : Fin 3) : 0 < point n x i :=
  positivePoint_pos (DyadicPoisson.cutoff n).lower_pos x i

theorem normalizer_pos (n : DyadicSeries.Scale) (x : Space) : 0 < normalizer n x := by
  exact inv_pos.mpr (Real.sqrt_pos.mpr (mul_pos (mul_pos (point_pos n x 0) (point_pos n x 1)) (point_pos n x 2)))

theorem contDiff_normalizer (n : DyadicSeries.Scale) : ContDiff ℝ ∞ (normalizer n) := by
  have hs (i : Fin 3) : ContDiff ℝ ∞ (fun x : Space => point n x i) :=
    (contDiff_coordinate i).comp (contDiff_positivePoint (DyadicPoisson.cutoff n).lower)
  have hp : ∀ x : Space, 0 < point n x 0 * point n x 1 * point n x 2 :=
    fun x => mul_pos (mul_pos (point_pos n x 0) (point_pos n x 1)) (point_pos n x 2)
  exact (((hs 0).mul (hs 1) |>.mul (hs 2)).sqrt (fun x => (hp x).ne')).inv
    (fun x => (Real.sqrt_pos.mpr (hp x)).ne')

theorem normalizer_eq (n : DyadicSeries.Scale) {x : Space} (hx : value n x ≠ 0) :
    normalizer n x = (Real.sqrt (x 0*x 1*x 2))⁻¹ := by
  have he : point n x = x := CompactCoupledWeight.positivePoint_eq (DyadicPoisson.cutoff n) hx
  simp only [normalizer,he]

/-- The reciprocal square root from the actual cubic AFE is included in the smooth cutoff. -/
def cutoff (n : DyadicSeries.Scale) : CompactCoupledWeight.Cutoff where
  value := fun x => value n x * normalizer n x
  smooth := (contDiff_value n).mul (contDiff_normalizer n)
  compact := (hasCompactSupport_value n).mul_right
  lower := (DyadicPoisson.cutoff n).lower
  lower_pos := (DyadicPoisson.cutoff n).lower_pos
  support_lower := fun x hx => (DyadicPoisson.cutoff n).support_lower x (mul_ne_zero_iff.mp hx).1

theorem cutoff_value_eq (n : DyadicSeries.Scale) (x : Space) :
    (cutoff n).value x = value n x / Real.sqrt (x 0*x 1*x 2) := by
  by_cases hx : value n x = 0
  · simp only [cutoff,hx,zero_mul,zero_div]
  · change value n x * normalizer n x = _
    rw [normalizer_eq n hx,div_eq_mul_inv]

/-- Multiplication by the genuine spatial normalizer commutes with the actual spectral integral. -/
theorem integrated_eq {q : ℕ} (χ : DirichletCharacter ℂ q) (T d c : ℝ)
    (n : DyadicSeries.Scale) (B : ℝ → ℝ → ℂ) (x : Space) :
    CompactCoupledWeight.integrated (cutoff n) χ T d c B x =
      (normalizer n x : ℂ) * CompactCoupledWeight.integrated (DyadicPoisson.cutoff n) χ T d c B x := by
  unfold CompactCoupledWeight.integrated
  rw [← integral_const_mul]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro t
  dsimp [CompactCoupledWeight.integrand,CompactCoupledWeight.spatial,cutoff,DyadicPoisson.cutoff]
  push_cast
  ring

/-- Exact division by sqrt(x1*x2*x3), valid even outside the positive support. -/
theorem integrated_eq_div_sqrt {q : ℕ} (χ : DirichletCharacter ℂ q) (T d c : ℝ)
    (n : DyadicSeries.Scale) (B : ℝ → ℝ → ℂ) (x : Space) :
    CompactCoupledWeight.integrated (cutoff n) χ T d c B x =
      CompactCoupledWeight.integrated (DyadicPoisson.cutoff n) χ T d c B x /
        (Real.sqrt (x 0*x 1*x 2) : ℂ) := by
  rw [integrated_eq]
  by_cases hx : value n x = 0
  · have he : CompactCoupledWeight.integrated (DyadicPoisson.cutoff n) χ T d c B x = 0 := by
      simp only [CompactCoupledWeight.integrated,CompactCoupledWeight.integrand,
        CompactCoupledWeight.spatial,DyadicPoisson.cutoff,hx,Complex.ofReal_zero,zero_mul,mul_zero,integral_zero]
    rw [he,mul_zero,zero_div]
  · rw [normalizer_eq n hx,Complex.ofReal_inv,div_eq_mul_inv,mul_comm]

def plus {q : ℕ} (χ : DirichletCharacter ℂ q) (T d c : ℝ) (n : DyadicSeries.Scale) : Space → ℂ :=
  CompactCoupledWeight.integrated (cutoff n) χ T d c plusKernel

def minus {q : ℕ} (χ : DirichletCharacter ℂ q) (T d c : ℝ) (n : DyadicSeries.Scale) : Space → ℂ :=
  CompactCoupledWeight.integrated (cutoff n) χ T d c minusKernel

def plusSchwartz {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {T d c : ℝ}
    (hT : 0 < T) (hd : 0 < d) (hc : 0 < c) (n : DyadicSeries.Scale) : SchwartzMap Space ℂ :=
  CompactCoupledWeight.schwartz (cutoff n) χ hT hd hc plusKernel contDiffOn_plusKernel
    (fun _ hx => measurable_plusKernel hx) (fun _ ha => expJetsOn_plusKernel ha)

def minusSchwartz {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {T d c : ℝ}
    (hT : 0 < T) (hd : 0 < d) (hc : 0 < c) (n : DyadicSeries.Scale) : SchwartzMap Space ℂ :=
  CompactCoupledWeight.schwartz (cutoff n) χ hT hd hc minusKernel contDiffOn_minusKernel
    (fun _ hx => measurable_minusKernel hx) (fun _ ha => expJetsOn_minusKernel ha)

/-- Exact normalized plus Poisson, now retaining the cubic reciprocal square-root weight. -/
theorem poisson_plus {q r : ℕ} [NeZero q] [NeZero r] (χ : DirichletCharacter ℂ q)
    {T d : ℝ} (hT : 0 < T) (hd : 0 < d) (n : DyadicSeries.Scale) :
    (∑' m : Fin 3 → ℤ, weightPlus (r := r) χ (frequencyVector m) *
      plus χ T d ((q*r : ℕ) : ℝ) n (latticePoint 3 1 m)) =
    ∑' m : Fin 3 → ℤ, CompleteCharacterSum.completeSum χ (m 0 : ZMod (q*r)) (m 1) (m 2) *
      𝓕 (plus χ T d ((q*r : ℕ) : ℝ) n) (latticePoint 3 (((q*r : ℕ) : ℝ)⁻¹) m) :=
  KloostermanPoisson.poisson_plus χ (plusSchwartz χ hT hd
    (show (0 : ℝ) < (q*r : ℕ) by exact_mod_cast NeZero.pos (q*r)) n)

theorem poisson_minus {q r : ℕ} [NeZero q] [NeZero r] (χ : DirichletCharacter ℂ q)
    {T d : ℝ} (hT : 0 < T) (hd : 0 < d) (n : DyadicSeries.Scale) :
    (∑' m : Fin 3 → ℤ, weightMinus (r := r) χ (frequencyVector m) *
      minus χ T d ((q*r : ℕ) : ℝ) n (latticePoint 3 1 m)) =
    ∑' m : Fin 3 → ℤ, (χ (-1)*CompleteCharacterSum.completeSum χ (-(m 0 : ZMod (q*r))) (m 1) (m 2)) *
      𝓕 (minus χ T d ((q*r : ℕ) : ℝ) n) (latticePoint 3 (((q*r : ℕ) : ℝ)⁻¹) m) :=
  KloostermanPoisson.poisson_minus χ (minusSchwartz χ hT hd
    (show (0 : ℝ) < (q*r : ℕ) by exact_mod_cast NeZero.pos (q*r)) n)

theorem absolute_summability_plus {q r : ℕ} [NeZero q] [NeZero r] (χ : DirichletCharacter ℂ q)
    {T d : ℝ} (hT : 0 < T) (hd : 0 < d) (n : DyadicSeries.Scale) :
    Summable (fun m : Fin 3 → ℤ => ‖weightPlus (r := r) χ (frequencyVector m) *
      plus χ T d ((q*r : ℕ) : ℝ) n (latticePoint 3 1 m)‖) ∧
    Summable (fun m : Fin 3 → ℤ => ‖CompleteCharacterSum.completeSum χ (m 0 : ZMod (q*r)) (m 1) (m 2) *
      𝓕 (plus χ T d ((q*r : ℕ) : ℝ) n) (latticePoint 3 (((q*r : ℕ) : ℝ)⁻¹) m)‖) := by
  let f := plusSchwartz χ hT hd (show (0 : ℝ) < (q*r : ℕ) by exact_mod_cast NeZero.pos (q*r)) n
  exact ⟨(summable_primal_plus χ f).norm,(summable_dual_plus χ f).norm⟩

theorem absolute_summability_minus {q r : ℕ} [NeZero q] [NeZero r] (χ : DirichletCharacter ℂ q)
    {T d : ℝ} (hT : 0 < T) (hd : 0 < d) (n : DyadicSeries.Scale) :
    Summable (fun m : Fin 3 → ℤ => ‖weightMinus (r := r) χ (frequencyVector m) *
      minus χ T d ((q*r : ℕ) : ℝ) n (latticePoint 3 1 m)‖) ∧
    Summable (fun m : Fin 3 → ℤ => ‖(χ (-1)*CompleteCharacterSum.completeSum χ (-(m 0 : ZMod (q*r))) (m 1) (m 2)) *
      𝓕 (minus χ T d ((q*r : ℕ) : ℝ) n) (latticePoint 3 (((q*r : ℕ) : ℝ)⁻¹) m)‖) := by
  let f := minusSchwartz χ hT hd (show (0 : ℝ) < (q*r : ℕ) by exact_mod_cast NeZero.pos (q*r)) n
  exact ⟨(summable_primal_minus χ f).norm,(summable_dual_minus χ f).norm⟩

end DirichletWeylBound.NormalizedDyadicWeight
