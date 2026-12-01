module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CoshStationaryPhase
public import LeanEval.DirichletWeyl.WeylBoundDraft.ProductMellin
public import LeanEval.DirichletWeyl.WeylBoundDraft.TriplePhaseStationaryProduct
import Mathlib

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex MeasureTheory Set Filter Real
open scoped Topology FourierTransform RealInnerProductSpace
namespace DirichletWeylBound.TriplePhaseStationaryGaussian
open ProductMellin
abbrev Vector := Space 3

def gaussian (b : Fin 3 → ℂ) (u : Vector) : ℂ := ∏ i, CoshStationaryPhase.gaussian (b i) (u i)
def factor (b : Fin 3 → ℂ) : ℂ := ∏ i, CoshStationaryPhase.gaussianFactor (b i)
def dual (b : Fin 3 → ℂ) (ξ : Vector) : ℂ := ∏ i, CoshStationaryPhase.dualGaussian (b i) (ξ i)

lemma integral_product (f : Fin 3 → ℝ → ℂ) :
    (∫ x : Vector, ∏ i, f i (x i))=∏ i, ∫ t : ℝ, f i t := by
  exact TriplePhaseStationaryProduct.integral_product f

lemma integrable_product {f : Fin 3 → ℝ → ℂ} (hf : ∀ i, Integrable (f i)) :
    Integrable (fun x : Vector => ∏ i, f i (x i)) := by
  exact TriplePhaseStationaryProduct.integrable_product hf

lemma integrable_gaussian {b : Fin 3 → ℂ} (hb : ∀ i, 0<(b i).re) : Integrable (gaussian b) :=
  integrable_product (fun i => CoshStationaryPhase.integrable_gaussian (hb i))

lemma continuous_gaussian (b : Fin 3 → ℂ) : Continuous (gaussian b) := by
  unfold gaussian CoshStationaryPhase.gaussian
  fun_prop

lemma continuous_dual (b : Fin 3 → ℂ) : Continuous (dual b) := by
  unfold dual CoshStationaryPhase.dualGaussian
  fun_prop

lemma fourierInv_gaussian {b : Fin 3 → ℂ} (hb : ∀ i, 0<(b i).re) (ξ : Vector) :
    𝓕⁻ (gaussian b) ξ=factor b*dual b ξ := by
  rw [fourierInv_eq_fourier_neg,Real.fourier_eq']
  have he (u : Vector) : Complex.exp ((-2*Real.pi*⟪u,-ξ⟫ : ℝ)*I)*gaussian b u=
      ∏ i, Complex.exp ((-2*Real.pi*u i*(-ξ i) : ℝ)*I)*CoshStationaryPhase.gaussian (b i) (u i) := by
    rw [gaussian,Finset.prod_mul_distrib,← Complex.exp_sum]
    congr 2
    simp [PiLp.inner_apply,RCLike.inner_apply,Fin.sum_univ_three]
    ring
  simp_rw [smul_eq_mul,he]
  rw [integral_product (fun i t => Complex.exp ((-2*Real.pi*t*(-ξ i) : ℝ)*I)*CoshStationaryPhase.gaussian (b i) t)]
  have hfour (i : Fin 3) : (∫ t : ℝ, Complex.exp ((-2*Real.pi*t*(-ξ i) : ℝ)*I)*
      CoshStationaryPhase.gaussian (b i) t)=
      CoshStationaryPhase.gaussianFactor (b i)*CoshStationaryPhase.dualGaussian (b i) (ξ i) := by
    have h := CoshStationaryPhase.fourierInv_gaussian (hb i) (ξ i)
    rw [fourierInv_eq_fourier_neg,fourier_real_eq_integral_exp_smul] at h
    simpa only [smul_eq_mul] using h
  simp_rw [hfour]
  exact Finset.prod_mul_distrib

lemma integral_fourierInv_mul {f g : Vector → ℂ} (hf : Integrable f) (hg : Integrable g) :
    (∫ u : Vector, (𝓕⁻ f) u*g u)=∫ ξ : Vector, f ξ*(𝓕⁻ g) ξ := by
  have h := VectorFourier.integral_bilin_fourierIntegral_eq_flip
    (ContinuousLinearMap.mul ℂ ℂ) (L := (-innerₗ Vector : Vector →ₗ[ℝ] Vector →ₗ[ℝ] ℝ))
    Real.continuous_fourierChar continuous_inner.neg hf hg
  have hflip : (-innerₗ Vector : Vector →ₗ[ℝ] Vector →ₗ[ℝ] ℝ).flip= -innerₗ Vector := by
    ext x y
    simp [real_inner_comm]
  rw [hflip] at h
  exact h

lemma gaussian_duality (H : SchwartzMap Vector ℂ) {b : Fin 3 → ℂ} (hb : ∀ i, 0<(b i).re) :
    (∫ u : Vector, H u*gaussian b u)=factor b*∫ ξ : Vector, (𝓕 H) ξ*dual b ξ := by
  have h := integral_fourierInv_mul (𝓕 H).integrable (integrable_gaussian hb)
  have hinv : 𝓕⁻ ((𝓕 H : SchwartzMap Vector ℂ) : Vector → ℂ)=(H : Vector → ℂ) := by
    change 𝓕⁻ (𝓕 (H : Vector → ℂ))=(H : Vector → ℂ)
    exact H.continuous.fourierInv_fourier_eq H.integrable (𝓕 H).integrable
  rw [hinv] at h
  rw [h,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with ξ
  rw [fourierInv_gaussian hb]
  ring

lemma norm_gaussian_le_one {b : Fin 3 → ℂ} (hb : ∀ i, 0≤(b i).re) (u : Vector) :
    ‖gaussian b u‖≤1 := by
  rw [gaussian,norm_prod]
  exact Finset.prod_le_one₀ (fun i _ => norm_nonneg _) (fun i _ => CoshStationaryPhase.norm_gaussian_le_one (hb i) (u i))

lemma norm_dual_le_one {b : Fin 3 → ℂ} (hb : ∀ i, 0≤(b i).re) (ξ : Vector) : ‖dual b ξ‖≤1 := by
  rw [dual,norm_prod]
  exact Finset.prod_le_one₀ (fun i _ => norm_nonneg _) (fun i _ => CoshStationaryPhase.norm_dualGaussian_le_one (hb i) (ξ i))

end DirichletWeylBound.TriplePhaseStationaryGaussian
