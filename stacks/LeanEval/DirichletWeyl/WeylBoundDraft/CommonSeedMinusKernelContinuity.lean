module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CommonSeedMinusGaussianFubini
import Mathlib.Data.Nat.Factorial.DoubleFactorial
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.CommonSeedMinusKernelContinuity
open Complex MeasureTheory Set CommonSeedMinusKernel
open scoped ComplexConjugate Topology

lemma integrand_clipped (φ ψ : ℝ → ℂ) {a b : ℝ}
    (hs : Function.support φ⊆Icc a b) (X y v : ℝ) :
    integrand φ ψ X y v=φ y*conj (Complex.exp
      (2*Real.pi*I*((-v+X^2*v/(v^2+(max a y)^2):ℝ):ℂ))*
      ψ (X^2*(max a y)/(v^2+(max a y)^2)))/((max a y:ℝ):ℂ)^2 := by
  by_cases hy : a≤y
  · simp only [integrand,max_eq_right hy]
  · have hz : φ y=0 := by
      by_contra hz
      exact hy (hs hz).1
    simp only [integrand,hz,zero_mul,zero_div]

lemma continuous_integrand (φ ψ : ℝ → ℂ) (hφ : Continuous φ) (hψ : Continuous ψ)
    {a b : ℝ} (ha : 0<a) (hs : Function.support φ⊆Icc a b) :
    Continuous (fun w : ℝ×(ℝ×ℝ) => integrand φ ψ w.1 w.2.1 w.2.2) := by
  simp_rw [integrand_clipped φ ψ hs]
  have hy (w : ℝ×(ℝ×ℝ)) : 0<max a w.2.1 := ha.trans_le (le_max_left _ _)
  have hd (w : ℝ×(ℝ×ℝ)) : w.2.2^2+(max a w.2.1)^2≠0 := by
    nlinarith [sq_nonneg w.2.2,sq_pos_of_pos (hy w)]
  have he (w : ℝ×(ℝ×ℝ)) : ((max a w.2.1:ℝ):ℂ)^2≠0 :=
    pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (hy w).ne')
  fun_prop (disch := first | exact hd | exact he)

/-- A locally uniform compact rectangle for the two geometric variables. -/
lemma support_subset (φ ψ : ℝ → ℂ) {a b c d R X : ℝ} (ha : 0<a) (hc : 0<c)
    (hφs : Function.support φ⊆Icc a b) (hψs : Function.support ψ⊆Icc c d)
    (hR : 0≤R) (hX : |X|≤R) :
    Function.support (fun w : ℝ×ℝ => integrand φ ψ X w.1 w.2)⊆
      Icc a b ×ˢ Icc (-(R^2*max 0 b/c+1)) (R^2*max 0 b/c+1) := by
  intro w hw
  have hφ : φ w.1≠0 := by intro hz; exact hw (by simp [integrand,hz])
  have hψ : ψ (X^2*w.1/(w.2^2+w.1^2))≠0 := by intro hz; exact hw (by simp [integrand,hz])
  have hy := hφs hφ
  have hy0 := ha.trans_le hy.1
  have hz := (hψs hψ).1
  have hden : 0<w.2^2+w.1^2 := by nlinarith [sq_nonneg w.2,sq_pos_of_pos hy0]
  have hz' := (le_div_iff₀ hden).mp hz
  have hX2 : X^2≤R^2 := by nlinarith [sq_abs X,sq_le_sq₀ (abs_nonneg X) hR |>.mpr hX]
  have hmul := (mul_le_mul_of_nonneg_right hX2 hy0.le).trans
    (mul_le_mul_of_nonneg_left (hy.2.trans (le_max_right 0 b)) (sq_nonneg R))
  have hv2 : w.2^2≤R^2*max 0 b/c := by
    apply (le_div_iff₀ hc).mpr
    nlinarith [mul_nonneg hc.le (sq_nonneg w.1)]
  have hnon : 0≤R^2*max 0 b/c := by positivity
  have hv : |w.2|≤R^2*max 0 b/c+1 := by nlinarith [sq_nonneg (|w.2|-1),sq_abs w.2]
  exact ⟨hy,abs_le.mp hv⟩

lemma integrable_integrand (φ ψ : ℝ → ℂ) (hφ : Continuous φ) (hψ : Continuous ψ)
    {a b c d : ℝ} (ha : 0<a) (hc : 0<c)
    (hφs : Function.support φ⊆Icc a b) (hψs : Function.support ψ⊆Icc c d) (X : ℝ) :
    Integrable (fun w : ℝ×ℝ => integrand φ ψ X w.1 w.2) := by
  apply ((continuous_integrand φ ψ hφ hψ ha hφs).comp (f := fun w : ℝ×ℝ => (X,w))
    (by fun_prop)).integrable_of_hasCompactSupport
  exact HasCompactSupport.of_support_subset_isCompact (isCompact_Icc.prod isCompact_Icc)
    (support_subset φ ψ ha hc hφs hψs (abs_nonneg X) le_rfl)

lemma value_eq_product (φ ψ : ℝ → ℂ) (hφ : Continuous φ) (hψ : Continuous ψ)
    {a b c d : ℝ} (ha : 0<a) (hc : 0<c)
    (hφs : Function.support φ⊆Icc a b) (hψs : Function.support ψ⊆Icc c d) (X : ℝ) :
    value φ ψ X=∫w : ℝ×ℝ,integrand φ ψ X w.1 w.2 ∂CommonSeedMinusGaussianFubini.geometricMeasure := by
  exact (integral_prod _ ((integrable_integrand φ ψ hφ hψ ha hc hφs hψs X).mono_measure
    (Measure.prod_mono Measure.restrict_le_self le_rfl))).symm

/-- The literal universal kernel is continuous, including the geometric threshold. -/
theorem continuous_value (φ ψ : ℝ → ℂ) (hφ : Continuous φ) (hψ : Continuous ψ)
    {a b c d : ℝ} (ha : 0<a) (hc : 0<c)
    (hφs : Function.support φ⊆Icc a b) (hψs : Function.support ψ⊆Icc c d) : Continuous (value φ ψ) := by
  simp_rw [funext (value_eq_product φ ψ hφ hψ ha hc hφs hψs)]
  apply continuous_iff_continuousAt.mpr
  intro X
  let R := |X|+1
  have hR : 0≤R := by dsimp [R]; positivity
  have hh := continuousOn_integral_of_compact_support (μ := CommonSeedMinusGaussianFubini.geometricMeasure)
    (f := fun (x : ℝ) (w : ℝ×ℝ) => integrand φ ψ x w.1 w.2)
    (s := Ioo (-R) R)
    (k := Icc a b ×ˢ Icc (-(R^2*max 0 b/c+1)) (R^2*max 0 b/c+1))
    (isCompact_Icc.prod isCompact_Icc)
    (continuous_integrand φ ψ hφ hψ ha hφs).continuousOn
    (fun x w hx hw => by
      by_contra hz
      exact hw (support_subset φ ψ ha hc hφs hψs hR (abs_le.mpr ⟨hx.1.le,hx.2.le⟩) hz))
  have hl : -R<X := by dsimp [R]; linarith [neg_abs_le X]
  have hu : X<R := by dsimp [R]; linarith [le_abs_self X]
  exact (hh X ⟨hl,hu⟩).continuousAt (Ioo_mem_nhds hl hu)

end DirichletWeylBound.CommonSeedMinusKernelContinuity
