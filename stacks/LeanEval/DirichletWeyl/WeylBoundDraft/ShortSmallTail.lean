module

public import LeanEval.DirichletWeyl.WeylBoundDraft.ShortSmallCutoff
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
open Complex Real Set MeasureTheory Filter
namespace DirichletWeylBound.ShortSmallTail
open ShortSmallCutoff

def kernel (u : ℝ) : ℝ := 1/(1+|u|)^2

lemma integrable_kernel : Integrable kernel := by
  change Integrable (fun u : ℝ => 1/(1+|u|)^2)
  have h := integrable_one_add_norm (E := ℝ) (μ := volume)
    (by norm_num : (Module.finrank ℝ ℝ : ℝ)<((2:ℕ):ℝ))
  simpa only [kernel,Real.norm_eq_abs,Real.rpow_neg_natCast,zpow_neg,zpow_natCast,one_div] using h

lemma kernel_nonneg (u : ℝ) : 0≤kernel u := by unfold kernel; positivity

lemma integral_scaled_kernel {Δ : ℝ} (hΔ : 0<Δ) :
    (∫ v : ℝ, 1/(1+Δ*|v|)^2)=(∫ u : ℝ, kernel u)/Δ := by
  have he : (fun v : ℝ => 1/(1+Δ*|v|)^2)=fun v => kernel (Δ*v) := by
    funext v
    simp only [kernel,abs_mul,abs_of_pos hΔ]
  rw [he,Measure.integral_comp_mul_left,abs_of_pos (inv_pos.mpr hΔ),smul_eq_mul]
  ring

lemma integrable_scaled_kernel {Δ : ℝ} (hΔ : 0<Δ) :
    Integrable (fun v : ℝ => 1/(1+Δ*|v|)^2) := by
  have h := integrable_kernel.comp_mul_left' hΔ.ne'
  simpa only [kernel,abs_mul,abs_of_pos hΔ] using h

lemma complement_bound (n : ℕ) {a p : ℝ → ℂ} {Δ R M : ℝ}
    (hΔ : 0<Δ) (hR : 0<R) (hM : 0≤M)
    (ha : ∀ v, ‖a v‖≤M/(1+Δ*|v|)^(n+2)) (hp : ∀ v, ‖p v‖≤1) (v : ℝ) :
    ‖(1-cutoff (v/R))*a v*p v‖≤(M/(1+Δ*R)^n)*(1/(1+Δ*|v|)^2) := by
  by_cases hv : |v|≤R
  · have hc : cutoff (v/R)=1 := one (by rw [abs_div,abs_of_pos hR]; exact (div_le_one hR).mpr hv)
    simp only [hc,sub_self,zero_mul,norm_zero]
    positivity
  · have hrv : R≤|v| := le_of_not_ge hv
    rw [norm_mul,norm_mul]
    calc
      _ ≤ 1*(M/(1+Δ*|v|)^(n+2))*1 := by gcongr; exact norm_complement_le_one _; exact ha v; exact hp v
      _ = M/((1+Δ*|v|)^n*(1+Δ*|v|)^2) := by rw [pow_add]; ring
      _ ≤ M/((1+Δ*R)^n*(1+Δ*|v|)^2) := by
        apply div_le_div_of_nonneg_left hM (by positivity)
        gcongr
      _ = _ := by rw [div_mul_eq_div_div]; ring

/-- The exterior estimate uses only the actual pointwise decay; no cutoff is differentiated. -/
theorem exists_tail_bound (n : ℕ) : ∃ C : ℝ, 0<C ∧
    ∀ (a p : ℝ → ℂ) (Δ R M : ℝ), 0<Δ → 0<R → 0≤M →
    (∀ v, ‖a v‖≤M/(1+Δ*|v|)^(n+2)) → (∀ v, ‖p v‖≤1) →
    ‖∫ v : ℝ, (1-cutoff (v/R))*a v*p v‖≤C*M/Δ/(1+Δ*R)^n := by
  let C := |∫ u : ℝ, kernel u|+1
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro a p Δ R M hΔ hR hM ha hp
  calc
    _ ≤ ∫ v : ℝ, (M/(1+Δ*R)^n)*(1/(1+Δ*|v|)^2) :=
      norm_integral_le_of_norm_le ((integrable_scaled_kernel hΔ).const_mul _)
        (Eventually.of_forall (complement_bound n hΔ hR hM ha hp))
    _ = (M/(1+Δ*R)^n)*((∫ u : ℝ, kernel u)/Δ) := by rw [integral_const_mul,integral_scaled_kernel hΔ]
    _ ≤ (M/(1+Δ*R)^n)*(C/Δ) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply div_le_div_of_nonneg_right _ hΔ.le
      exact (le_abs_self _).trans (by dsimp [C]; linarith)
    _ = _ := by ring

end DirichletWeylBound.ShortSmallTail
