module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CompactPoincareSeries
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Calculus.FDeriv.Star

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.CompactEuclideanGreen
open CompactPoincareSeries MeasureTheory Complex
open scoped ComplexConjugate ContDiff

/-- Literal directional Fréchet derivative in the complex plane viewed as R². -/
def D (f : ℂ → ℂ) (v : ℂ) (z : ℂ) : ℂ := fderiv ℝ f z v

/-- The negative Euclidean Laplacian in the standard real coordinate directions. -/
def lap (f : ℂ → ℂ) (z : ℂ) : ℂ := -(D (D f 1) 1 z + D (D f I) I z)

/-- Literal negative hyperbolic Laplacian, before changing variables to H. -/
def hypLap (f : ℂ → ℂ) (z : ℂ) : ℂ := (z.im : ℂ)^2 * lap f z

theorem upper_open : IsOpen upper := isOpen_lt continuous_const Complex.continuous_im

theorem smooth_D {f : ℂ → ℂ} (hf : ContDiff ℝ ∞ f) (v : ℂ) :
    ContDiff ℝ ∞ (D f v) := (hf.fderiv_right (by simp)).clm_apply contDiff_const

theorem smoothOn_D {f : ℂ → ℂ} (hf : ContDiffOn ℝ ∞ f upper) (v : ℂ) :
    ContDiffOn ℝ ∞ (D f v) upper :=
  (hf.fderiv_of_isOpen upper_open (by simp)).clm_apply contDiffOn_const

theorem support_D {f : ℂ → ℂ} (hs : SeedSupport f) (v : ℂ) : SeedSupport (D f v) :=
  ⟨hs.1.fderiv_apply ℝ v, (tsupport_fderiv_apply_subset ℝ v).trans hs.2⟩

theorem D_star (f : ℂ → ℂ) (v z : ℂ) : D (fun w => conj (f w)) v z = conj (D f v z) := by
  change fderiv ℝ (fun w => star (f w)) z v = star (fderiv ℝ f z v)
  simp only [fderiv_star, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, starL'_apply]

/-- A compact seed times a merely locally smooth function is still globally integrable. -/
theorem integrable_pair {φ g : ℂ → ℂ} (hs : SeedSupport φ)
    (hφ : Continuous φ) (hg : ContinuousOn g upper) :
    Integrable (fun z => φ z * conj (g z)) := by
  have hc : Continuous (fun z => φ z * conj (g z)) :=
    (hφ.continuousOn.mul hg.star).continuous_of_tsupport_subset upper_open
      (tsupport_mul_subset_left.trans hs.2)
  exact hc.integrable_of_hasCompactSupport hs.1.mul_right

/-- Genuine R² integration by parts; no bounded-domain boundary term is assumed away. -/
theorem integration_by_parts {φ g : ℂ → ℂ} (hs : SeedSupport φ)
    (hφ : ContDiff ℝ ∞ φ) (hg : ContDiffOn ℝ ∞ g upper) (v : ℂ) :
    (∫ z, D φ v z * conj (g z)) = -(∫ z, φ z * conj (D g v z)) := by
  have hi := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (v := v) (f := φ) (g := fun z => conj (g z))
    (integrable_pair (support_D hs v) (smooth_D hφ v).continuous hg.continuousOn)
    (by
      change Integrable (fun z => φ z * D (fun w => conj (g w)) v z)
      simp_rw [D_star]
      exact integrable_pair hs hφ.continuous (smoothOn_D hg v).continuousOn)
    (integrable_pair hs hφ.continuous hg.continuousOn)
    (fun z _ => hφ.differentiable (by simp) z)
    (fun z hz => (hg.differentiableOn (by simp) z (hs.2 hz)).differentiableAt
      (upper_open.mem_nhds (hs.2 hz)) |>.star)
  change (∫ z, φ z * D (fun w => conj (g w)) v z) = -(∫ z, D φ v z * conj (g z)) at hi
  simp_rw [D_star] at hi
  simpa only [neg_neg] using congrArg Neg.neg hi.symm

/-- Exact compact-seed energy pairing in each real direction. -/
theorem second_pair {φ g : ℂ → ℂ} (hs : SeedSupport φ)
    (hφ : ContDiff ℝ ∞ φ) (hg : ContDiffOn ℝ ∞ g upper) (v : ℂ) :
    (∫ z, D (D φ v) v z * conj (g z)) = -(∫ z, D φ v z * conj (D g v z)) :=
  integration_by_parts (support_D hs v) (smooth_D hφ v) hg v

theorem second_symmetry {φ g : ℂ → ℂ} (hs : SeedSupport φ)
    (hφ : ContDiff ℝ ∞ φ) (hg : ContDiffOn ℝ ∞ g upper) (v : ℂ) :
    (∫ z, D (D φ v) v z * conj (g z)) = ∫ z, φ z * conj (D (D g v) v z) := by
  rw [second_pair hs hφ hg v, integration_by_parts hs hφ (smoothOn_D hg v) v, neg_neg]

/-- Compactly supported Euclidean Green identity against a smooth function on H. -/
theorem green {φ g : ℂ → ℂ} (hs : SeedSupport φ)
    (hφ : ContDiff ℝ ∞ φ) (hg : ContDiffOn ℝ ∞ g upper) :
    (∫ z, lap φ z * conj (g z)) = ∫ z, φ z * conj (lap g z) := by
  have h1 := integrable_pair (support_D (support_D hs 1) 1)
    (smooth_D (smooth_D hφ 1) 1).continuous hg.continuousOn
  have hI := integrable_pair (support_D (support_D hs I) I)
    (smooth_D (smooth_D hφ I) I).continuous hg.continuousOn
  have h1' := integrable_pair hs hφ.continuous (smoothOn_D (smoothOn_D hg 1) 1).continuousOn
  have hI' := integrable_pair hs hφ.continuous (smoothOn_D (smoothOn_D hg I) I).continuousOn
  simp only [lap, neg_mul, add_mul, map_neg, map_add, mul_neg, mul_add,
    integral_neg, integral_add h1 hI, integral_add h1' hI']
  rw [second_symmetry hs hφ hg 1, second_symmetry hs hφ hg I]

/-- The true nonnegative Dirichlet energy, with the chosen negative-Laplacian convention. -/
theorem energy {φ : ℂ → ℂ} (hs : SeedSupport φ) (hφ : ContDiff ℝ ∞ φ) :
    (∫ z, lap φ z * conj (φ z)) =
      ((∫ z, ‖D φ 1 z‖^2 + ‖D φ I z‖^2) : ℝ) := by
  have h1 := integrable_pair (support_D (support_D hs 1) 1)
    (smooth_D (smooth_D hφ 1) 1).continuous hφ.continuous.continuousOn
  have hI := integrable_pair (support_D (support_D hs I) I)
    (smooth_D (smooth_D hφ I) I).continuous hφ.continuous.continuousOn
  have hj1 := integrable_pair (support_D hs 1) (smooth_D hφ 1).continuous
    (smooth_D hφ 1).continuous.continuousOn
  have hjI := integrable_pair (support_D hs I) (smooth_D hφ I).continuous
    (smooth_D hφ I).continuous.continuousOn
  simp only [lap, neg_mul, add_mul, integral_neg, integral_add h1 hI]
  rw [second_pair hs hφ hφ.contDiffOn 1, second_pair hs hφ hφ.contDiffOn I]
  rw [← neg_add, neg_neg, ← integral_add hj1 hjI]
  simp_rw [Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.ofReal_add, integral_complex_ofReal]

end DirichletWeylBound.CompactEuclideanGreen
