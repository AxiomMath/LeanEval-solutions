module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CompactEuclideanGreen

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.CompactC2Green
open CompactPoincareSeries CompactEuclideanGreen MeasureTheory Complex
open scoped ComplexConjugate ContDiff

theorem continuousOn_D {f : ℂ → ℂ} (hf : ContDiffOn ℝ 1 f upper) (v : ℂ) :
    ContinuousOn (D f v) upper :=
  (hf.continuousOn_fderiv_of_isOpen upper_open (by norm_num)).clm_apply continuousOn_const

theorem contDiffOn_D {f : ℂ → ℂ} (hf : ContDiffOn ℝ 2 f upper) (v : ℂ) :
    ContDiffOn ℝ 1 (D f v) upper :=
  (hf.fderiv_of_isOpen upper_open (by norm_num)).clm_apply contDiffOn_const

/-- Only one derivative of the second function is needed for compact-seed integration by parts. -/
theorem integration_by_parts {φ g : ℂ → ℂ} (hs : SeedSupport φ)
    (hφ : ContDiff ℝ ∞ φ) (hg : ContDiffOn ℝ 1 g upper) (v : ℂ) :
    (∫ z, D φ v z * conj (g z)) = -(∫ z, φ z * conj (D g v z)) := by
  have hi := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (v := v) (f := φ) (g := fun z => conj (g z))
    (integrable_pair (support_D hs v) (smooth_D hφ v).continuous hg.continuousOn)
    (by
      change Integrable (fun z => φ z * D (fun w => conj (g w)) v z)
      simp_rw [D_star]
      exact integrable_pair hs hφ.continuous (continuousOn_D hg v))
    (integrable_pair hs hφ.continuous hg.continuousOn)
    (fun z _ => hφ.differentiable (by simp) z)
    (fun z hz => (hg.differentiableOn (by norm_num) z (hs.2 hz)).differentiableAt
      (upper_open.mem_nhds (hs.2 hz)) |>.star)
  change (∫ z, φ z * D (fun w => conj (g w)) v z) = -(∫ z, D φ v z * conj (g z)) at hi
  simp_rw [D_star] at hi
  simpa only [neg_neg] using congrArg Neg.neg hi.symm

theorem second_symmetry {φ g : ℂ → ℂ} (hs : SeedSupport φ)
    (hφ : ContDiff ℝ ∞ φ) (hg : ContDiffOn ℝ 2 g upper) (v : ℂ) :
    (∫ z, D (D φ v) v z * conj (g z)) = ∫ z, φ z * conj (D (D g v) v z) := by
  rw [integration_by_parts (support_D hs v) (smooth_D hφ v) (hg.of_le (by norm_num)) v,
    integration_by_parts hs hφ (contDiffOn_D hg v) v, neg_neg]

/-- Euclidean weak Green with the exact C² regularity proved for the actual Eisenstein families. -/
theorem green {φ g : ℂ → ℂ} (hs : SeedSupport φ)
    (hφ : ContDiff ℝ ∞ φ) (hg : ContDiffOn ℝ 2 g upper) :
    (∫ z, lap φ z * conj (g z)) = ∫ z, φ z * conj (lap g z) := by
  have h1 := integrable_pair (support_D (support_D hs 1) 1)
    (smooth_D (smooth_D hφ 1) 1).continuous hg.continuousOn
  have hI := integrable_pair (support_D (support_D hs I) I)
    (smooth_D (smooth_D hφ I) I).continuous hg.continuousOn
  have h1' := integrable_pair hs hφ.continuous (continuousOn_D (contDiffOn_D hg 1) 1)
  have hI' := integrable_pair hs hφ.continuous (continuousOn_D (contDiffOn_D hg I) I)
  simp only [lap, neg_mul, add_mul, map_neg, map_add, mul_neg, mul_add,
    integral_neg, integral_add h1 hI, integral_add h1' hI']
  rw [second_symmetry hs hφ hg 1, second_symmetry hs hφ hg I]

theorem continuousOn_lap {g : ℂ → ℂ} (hg : ContDiffOn ℝ 2 g upper) :
    ContinuousOn (lap g) upper :=
  ((continuousOn_D (contDiffOn_D hg 1) 1).add (continuousOn_D (contDiffOn_D hg I) I)).neg

theorem continuousOn_hypLap {g : ℂ → ℂ} (hg : ContDiffOn ℝ 2 g upper) :
    ContinuousOn (hypLap g) upper :=
  ((Complex.continuous_ofReal.comp Complex.continuous_im).pow 2).continuousOn.mul
    (continuousOn_lap hg)

end DirichletWeylBound.CompactC2Green
