module
public import LeanEval.DirichletWeyl.WeylBoundDraft.KLCompactGamma
public import LeanEval.DirichletWeyl.WeylBoundDraft.GammaApproximateIdentityVarying

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.KLSpectralSlice
open Complex Set Filter MeasureTheory Metric GammaProbabilityKernel
open scoped Topology

def cutoffFactor (a t e r : ℝ) : ℝ :=
  KLCompactGamma.factor e (max ((t+a)/2) ((t+r)/2))

lemma continuous_cutoffFactor {a t : ℝ} (ha : 0<a) (ht : 0<t) (e : ℝ) :
    Continuous (cutoffFactor a t e) := by
  apply continuous_iff_continuousAt.mpr
  intro r
  have hp : 0<max ((t+a)/2) ((t+r)/2) := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  exact (KLCompactGamma.continuousAt_factor (p := (e,max ((t+a)/2) ((t+r)/2))) hp).comp
    (f := fun r:ℝ => (e,max ((t+a)/2) ((t+r)/2))) (by fun_prop)

lemma cutoffFactor_eq {a r : ℝ} (har : a≤r) (t e : ℝ) :
    cutoffFactor a t e r=KLCompactGamma.factor e ((t+r)/2) := by
  rw [cutoffFactor,max_eq_right (by linarith)]

lemma continuous_test {a t : ℝ} (ha : 0<a) (ht : 0<t)
    {g : ℝ → ℂ} (hg : Continuous g) (e : ℝ) :
    Continuous (fun r:ℝ => (cutoffFactor a t e r:ℂ)*g r) :=
  (Complex.continuous_ofReal.comp (continuous_cutoffFactor ha ht e)).mul hg

lemma compact_test {a t e : ℝ} {g : ℝ → ℂ} (hg : HasCompactSupport g) :
    HasCompactSupport (fun r:ℝ => (cutoffFactor a t e r:ℂ)*g r) := hg.mul_left

/-- The cutoff is outside the support only; it gives continuous compact tests without changing any
actual positive spectral value. -/
lemma uniformly_test {a b t : ℝ} (ha : 0<a) (ht : 0<t)
    {g : ℝ → ℂ} (hg : Continuous g) (hgc : HasCompactSupport g)
    (hgs : Function.support g⊆Icc a b) :
    TendstoUniformly (fun e r => (cutoffFactor a t e r:ℂ)*g r)
      (fun r => (cutoffFactor a t 0 r:ℂ)*g r) (𝓝[>] (0:ℝ)) := by
  obtain ⟨M,hM⟩ := hgc.exists_bound_of_continuousOn hg.continuousOn
  let C := max 1 M
  have hC : 0<C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hnorm (r:ℝ) : ‖g r‖≤C := by
    by_cases hr : g r=0
    · simp [hr,hC.le]
    · exact (hM r (subset_tsupport g hr)).trans (le_max_right _ _)
  have hlim := KLCompactGamma.tendsto_uniformly (b := (t+b)/2) (show 0<(t+a)/2 by linarith)
  apply tendstoUniformly_iff.mpr
  intro z hz
  filter_upwards [tendstoUniformlyOn_iff.mp hlim (z/C) (div_pos hz hC)] with e he r
  by_cases hr : g r=0
  · simpa [hr] using hz
  have hrs := hgs hr
  have hyr : (t+r)/2∈Icc ((t+a)/2) ((t+b)/2) := ⟨by linarith [hrs.1],by linarith [hrs.2]⟩
  have hdist := he ((t+r)/2) hyr
  rw [cutoffFactor_eq hrs.1,cutoffFactor_eq hrs.1,dist_eq_norm,←sub_mul,norm_mul,←Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs]
  have hd : |KLCompactGamma.factor 0 ((t+r)/2)-KLCompactGamma.factor e ((t+r)/2)|<z/C := by
    simpa only [Real.dist_eq] using hdist
  calc
    _ ≤ |KLCompactGamma.factor 0 ((t+r)/2)-KLCompactGamma.factor e ((t+r)/2)| * C :=
      mul_le_mul_of_nonneg_left (hnorm r) (abs_nonneg _)
    _ < (z/C)*C := mul_lt_mul_of_pos_right hd hC
    _ = z := div_mul_cancel₀ _ hC.ne'

/-- The true Gamma multiplier in one spectral slice can be passed to the imaginary axis. -/
theorem tendsto_slice {a b t : ℝ} (ha : 0<a) (ht : 0<t)
    {g : ℝ → ℂ} (hg : Continuous g) (hgc : HasCompactSupport g)
    (hgs : Function.support g⊆Icc a b) :
    Tendsto (fun e => ∫r:ℝ,(kappa e ((t-r)/2):ℂ)*
      (KLCompactGamma.factor e ((t+r)/2):ℂ)*g r) (𝓝[>] (0:ℝ))
      (𝓝 ((2:ℂ)*(KLCompactGamma.factor 0 t:ℂ)*g t)) := by
  have h := GammaApproximateIdentityVarying.tendsto_integral_half_difference
    (fun e _ => ⟨continuous_test ha ht hg e,compact_test hgc⟩)
    (continuous_test ha ht hg 0) (compact_test hgc) (uniformly_test ha ht hg hgc hgs) t
  have heq (e r:ℝ) : (cutoffFactor a t e r:ℂ)*g r=
      (KLCompactGamma.factor e ((t+r)/2):ℂ)*g r := by
    by_cases hr : g r=0
    · simp [hr]
    · rw [cutoffFactor_eq (hgs hr).1]
  simp_rw [heq] at h
  rw [show (t+t)/2=t by ring] at h
  simpa only [mul_assoc] using h

end DirichletWeylBound.KLSpectralSlice
