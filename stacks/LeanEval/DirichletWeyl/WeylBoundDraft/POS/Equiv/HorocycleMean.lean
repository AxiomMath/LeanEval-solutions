module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CompactEuclideanGreen
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

set_option maxSynthPendingDepth 3

/-!
# Horocycle means of Laplace eigenfunctions satisfy the Euler ODE

For `G` smooth on the upper half plane, `1`-periodic, with `hypLap G = μ G`, the horocycle mean
`a(y) = ∫₀¹ G(x+iy) dx` is `C²` on `(0,∞)` and `y² a'' = -μ a`.
-/

@[expose] public section

noncomputable section
namespace DirichletWeylBound.POS
open Complex MeasureTheory Set Filter CompactEuclideanGreen CompactPoincareSeries
open scoped ContDiff Topology Interval

/-- Differentiation under `∫₀¹ dx` for a family jointly continuous in `(y,x)` on `(0,∞)×ℝ`. -/
theorem hasDerivAt_integral_unit {P Q : ℝ → ℝ → ℂ}
    (hP : ∀ y, 0 < y → ∀ x, HasDerivAt (fun y => P y x) (Q y x) y)
    (hPc : ContinuousOn (Function.uncurry P) (Ioi 0 ×ˢ univ))
    (hQc : ContinuousOn (Function.uncurry Q) (Ioi 0 ×ˢ univ)) {y₀ : ℝ} (hy₀ : 0 < y₀) :
    HasDerivAt (fun y => ∫ x in (0:ℝ)..1, P y x) (∫ x in (0:ℝ)..1, Q y₀ x) y₀ := by
  have hK : IsCompact (Icc (y₀/2) (2*y₀) ×ˢ Icc (0:ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  have hKsub : Icc (y₀/2) (2*y₀) ×ˢ Icc (0:ℝ) 1 ⊆ Ioi 0 ×ˢ univ := by
    intro p hp
    exact ⟨lt_of_lt_of_le (by linarith) hp.1.1, mem_univ _⟩
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hQc.mono hKsub)
  have hslice : ∀ y, 0 < y → ContinuousOn (fun x => P y x) (Icc 0 1) := by
    intro y hy
    exact (hPc.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun x _ => ⟨hy, mem_univ _⟩))
  have hQslice : ∀ y, 0 < y → ContinuousOn (fun x => Q y x) (Icc 0 1) := by
    intro y hy
    exact (hQc.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun x _ => ⟨hy, mem_univ _⟩))
  have hs : Icc (y₀/2) (2*y₀) ∈ 𝓝 y₀ := Icc_mem_nhds (by linarith) (by linarith)
  have hI : Ι (0:ℝ) 1 ⊆ Icc (0:ℝ) 1 := by
    rw [uIoc_of_le zero_le_one]; exact Ioc_subset_Icc_self
  have := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := 0) (b := 1) (F := P) (F' := Q) (bound := fun _ => C) hs
    (Filter.Eventually.mono (Ioi_mem_nhds hy₀) fun y hy =>
      ((hslice y hy).mono hI).aestronglyMeasurable measurableSet_uIoc)
    ((hslice y₀ hy₀).intervalIntegrable_of_Icc zero_le_one)
    (((hQslice y₀ hy₀).mono hI).aestronglyMeasurable measurableSet_uIoc)
    (Filter.Eventually.of_forall fun t ht y hy => by
      have := hC (y, t) ⟨hy, hI ht⟩
      simpa using this)
    (by simp)
    (Filter.Eventually.of_forall fun t ht y hy =>
      hP y (lt_of_lt_of_le (by linarith) hy.1) t)
  exact this.2

theorem hasDerivAt_vert {G : ℂ → ℂ} {x y : ℝ} (hG : DifferentiableAt ℝ G ((x:ℂ) + (y:ℂ) * I)) :
    HasDerivAt (fun y : ℝ => G ((x:ℂ) + (y:ℂ) * I)) (D G I ((x:ℂ) + (y:ℂ) * I)) y := by
  have hp : HasDerivAt (fun y : ℝ => (x:ℂ) + (y:ℂ) * I) I y :=
    (((hasDerivAt_id y).ofReal_comp.mul_const I).const_add (x:ℂ)).congr_deriv (by simp)
  exact hG.hasFDerivAt.comp_hasDerivAt y hp

theorem hasDerivAt_horiz {G : ℂ → ℂ} {x y : ℝ} (hG : DifferentiableAt ℝ G ((x:ℂ) + (y:ℂ) * I)) :
    HasDerivAt (fun x : ℝ => G ((x:ℂ) + (y:ℂ) * I)) (D G 1 ((x:ℂ) + (y:ℂ) * I)) x := by
  have hp : HasDerivAt (fun x : ℝ => (x:ℂ) + (y:ℂ) * I) 1 x :=
    ((hasDerivAt_id x).ofReal_comp.add_const ((y:ℂ) * I)).congr_deriv (by simp)
  exact hG.hasFDerivAt.comp_hasDerivAt x hp

theorem continuousOn_chart {f : ℂ → ℂ} (hf : ContinuousOn f upper) :
    ContinuousOn (fun p : ℝ × ℝ => f ((p.2:ℂ) + (p.1:ℂ) * I)) (Ioi 0 ×ˢ univ) := by
  refine hf.comp (by fun_prop : Continuous fun p : ℝ × ℝ => (p.2:ℂ) + (p.1:ℂ) * I).continuousOn ?_
  intro p hp
  simpa [upper] using hp.1

theorem chart_mem_upper {x y : ℝ} (hy : 0 < y) : (x:ℂ) + (y:ℂ) * I ∈ upper := by
  simpa [upper] using hy

/-- The horocycle mean. -/
def hmean (G : ℂ → ℂ) (y : ℝ) : ℂ := ∫ x in (0:ℝ)..1, G ((x:ℂ) + (y:ℂ) * I)

theorem hasDerivAt_hmean {f : ℂ → ℂ} (hf : ContDiffOn ℝ ∞ f upper) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (hmean f) (hmean (D f I) y) y := by
  have hD := smoothOn_D hf I
  refine hasDerivAt_integral_unit (P := fun y x => f ((x:ℂ) + (y:ℂ) * I))
    (Q := fun y x => D f I ((x:ℂ) + (y:ℂ) * I)) ?_ ?_ ?_ hy
  · intro y hy x
    exact hasDerivAt_vert ((hf.contDiffAt (upper_open.mem_nhds (chart_mem_upper hy))).differentiableAt
      (by simp))
  · exact continuousOn_chart hf.continuousOn
  · exact continuousOn_chart hD.continuousOn

theorem integral_D_horiz {g : ℂ → ℂ} (hg : ContDiffOn ℝ ∞ g upper)
    (hper : ∀ z ∈ upper, g (z + 1) = g z) {y : ℝ} (hy : 0 < y) :
    hmean (D g 1) y = 0 := by
  have hD := smoothOn_D hg 1
  have hint : IntervalIntegrable (fun x : ℝ => D g 1 ((x:ℂ) + (y:ℂ) * I)) volume 0 1 := by
    refine ContinuousOn.intervalIntegrable_of_Icc zero_le_one ?_
    exact (hD.continuousOn.comp (by fun_prop : Continuous fun x : ℝ => (x:ℂ) + (y:ℂ) * I).continuousOn
      (fun x _ => chart_mem_upper hy))
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun x : ℝ => g ((x:ℂ) + (y:ℂ) * I)) (a := 0) (b := 1)
    (fun x _ => hasDerivAt_horiz ((hg.contDiffAt (upper_open.mem_nhds (chart_mem_upper hy))).differentiableAt
      (by simp))) hint
  unfold hmean
  rw [this]
  have h1 := hper ((0:ℝ) + (y:ℂ) * I) (by simpa using chart_mem_upper (x := 0) hy)
  simp only [Complex.ofReal_one, Complex.ofReal_zero] at h1 ⊢
  rw [← h1]; ring_nf

theorem D_periodic {f : ℂ → ℂ} (hper : ∀ z ∈ upper, f (z + 1) = f z) (v : ℂ) :
    ∀ z ∈ upper, D f v (z + 1) = D f v z := by
  intro z hz
  have he : (fun w => f (w + 1)) =ᶠ[𝓝 z] f := by
    filter_upwards [upper_open.mem_nhds hz] with w hw using hper w hw
  have := he.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp_add_right] at this
  simp only [D]
  rw [this]

theorem intervalIntegrable_chart {f : ℂ → ℂ} (hf : ContinuousOn f upper) {y : ℝ} (hy : 0 < y) :
    IntervalIntegrable (fun x : ℝ => f ((x:ℂ) + (y:ℂ) * I)) volume 0 1 :=
  ContinuousOn.intervalIntegrable_of_Icc zero_le_one
    (hf.comp (by fun_prop : Continuous fun x : ℝ => (x:ℂ) + (y:ℂ) * I).continuousOn
      (fun x _ => chart_mem_upper hy))

theorem hmean_euler {G : ℂ → ℂ} {μ : ℂ} (hG : ContDiffOn ℝ ∞ G upper)
    (hper : ∀ z ∈ upper, G (z + 1) = G z) (heig : ∀ z ∈ upper, hypLap G z = μ * G z)
    {y : ℝ} (hy : 0 < y) :
    (y:ℂ)^2 * hmean (D (D G I) I) y = -μ * hmean G y := by
  have h1 := smoothOn_D hG 1
  have h2 := smoothOn_D hG I
  have h11 := smoothOn_D h1 1
  have h22 := smoothOn_D h2 I
  have h0 : hmean (D (D G 1) 1) y = 0 := integral_D_horiz h1 (D_periodic hper 1) hy
  have hpt : ∀ x : ℝ, (y:ℂ)^2 * (D (D G 1) 1 ((x:ℂ) + (y:ℂ) * I) + D (D G I) I ((x:ℂ) + (y:ℂ) * I))
      = -μ * G ((x:ℂ) + (y:ℂ) * I) := by
    intro x
    have := heig _ (chart_mem_upper (x := x) hy)
    simp only [hypLap, lap] at this
    simp at this
    linear_combination (-1:ℂ) * this
  have hsum : hmean (D (D G 1) 1) y + hmean (D (D G I) I) y
      = ∫ x in (0:ℝ)..1, (D (D G 1) 1 ((x:ℂ) + (y:ℂ) * I) + D (D G I) I ((x:ℂ) + (y:ℂ) * I)) :=
    (intervalIntegral.integral_add (intervalIntegrable_chart h11.continuousOn hy)
      (intervalIntegrable_chart h22.continuousOn hy)).symm
  rw [h0, zero_add] at hsum
  rw [hsum, ← intervalIntegral.integral_const_mul]
  simp_rw [hpt]
  unfold hmean
  rw [intervalIntegral.integral_const_mul]

/-- The horocycle mean of a periodic Laplace eigenfunction solves the Euler equation `y² a'' = -μ a`. -/
theorem hmean_ode {G : ℂ → ℂ} {μ : ℂ} (hG : ContDiffOn ℝ ∞ G upper)
    (hper : ∀ z ∈ upper, G (z + 1) = G z) (heig : ∀ z ∈ upper, hypLap G z = μ * G z) :
    ContDiffOn ℝ 2 (hmean G) (Ioi 0) ∧
      ∀ y : ℝ, 0 < y → (y:ℂ)^2 * deriv (deriv (hmean G)) y = -μ * hmean G y := by
  have h2 := smoothOn_D hG I
  have hd1 : ∀ y : ℝ, 0 < y → HasDerivAt (hmean G) (hmean (D G I) y) y := fun y hy =>
    hasDerivAt_hmean hG hy
  have hd2 : ∀ y : ℝ, 0 < y → HasDerivAt (hmean (D G I)) (hmean (D (D G I) I) y) y := fun y hy =>
    hasDerivAt_hmean h2 hy
  have hder1 : EqOn (deriv (hmean G)) (hmean (D G I)) (Ioi 0) := fun y hy => (hd1 y hy).deriv
  have hder2 : ∀ y : ℝ, 0 < y → deriv (deriv (hmean G)) y = hmean (D (D G I) I) y := by
    intro y hy
    have : deriv (hmean G) =ᶠ[𝓝 y] hmean (D G I) :=
      Filter.eventually_of_mem (Ioi_mem_nhds hy) hder1
    rw [this.deriv_eq]
    exact (hd2 y hy).deriv
  refine ⟨?_, fun y hy => ?_⟩
  · have hdiff : DifferentiableOn ℝ (hmean G) (Ioi 0) := fun y hy => (hd1 y hy).differentiableAt.differentiableWithinAt
    have hd1' : DifferentiableOn ℝ (hmean (D G I)) (Ioi 0) := fun y hy =>
      (hd2 y hy).differentiableAt.differentiableWithinAt
    have hcont : ContinuousOn (hmean (D (D G I) I)) (Ioi 0) := by
      have hc : ContinuousOn (fun y : ℝ => -(↑y:ℂ)⁻¹^2 * ((hmean G y) * (μ))) (Ioi 0) := by
        refine ContinuousOn.mul ?_ (hdiff.continuousOn.mul continuousOn_const)
        exact (((Complex.continuous_ofReal.continuousOn).inv₀ (fun y hy => by
          exact_mod_cast (ne_of_gt hy))).pow 2).neg
      refine hc.congr fun y hy => ?_
      have := hmean_euler hG hper heig hy
      have hy' : (y:ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hy)
      field_simp
      linear_combination this
    rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
    refine ⟨hdiff, by simp, ?_⟩
    refine ContDiffOn.congr ?_ hder1
    rw [show (1 : WithTop ℕ∞) = 0 + 1 by norm_num, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
    refine ⟨hd1', by simp, ?_⟩
    rw [contDiffOn_zero]
    refine hcont.congr fun y hy => (hd2 y hy).deriv
  · rw [hder2 y hy]
    exact hmean_euler hG hper heig hy

end DirichletWeylBound.POS
