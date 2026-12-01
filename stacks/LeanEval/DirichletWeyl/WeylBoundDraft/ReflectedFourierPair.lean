module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CompactFourierPairing
public import LeanEval.DirichletWeyl.WeylBoundDraft.LogarithmicFourierPhase

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.ReflectedFourierPair
open Complex MeasureTheory Set
open LogarithmicTranslationFourier
open scoped FourierTransform ComplexConjugate ContDiff

lemma fourier_translate (f : ℝ → ℂ) (L ξ : ℝ) :
    𝓕 (fun x=>f (x+L)) ξ=phase L ξ*𝓕 f ξ := by
  have h := congrFun (VectorFourier.fourierIntegral_comp_add_right
    Real.fourierChar volume (innerₗ ℝ) f L) ξ
  simpa only [phase,Circle.smul_def,smul_eq_mul,innerₗ_apply_apply,RCLike.inner_apply,
    conj_trivial,mul_comm L ξ] using! h

lemma fourier_reflection (g : ℝ → ℂ) (L ξ : ℝ) :
    𝓕 (fun x=>g (-x-L)) ξ=phase L ξ*𝓕 g (-ξ) := by
  have h := fourier_translate (fun x=>g (-x)) L ξ
  have hn : 𝓕 (fun x=>g (-x)) ξ=𝓕 g (-ξ) :=
    Real.fourier_comp_linearIsometry (LinearIsometryEquiv.neg ℝ) g ξ
  simpa only [neg_add,sub_eq_add_neg,hn] using h

lemma support_reflection (g : ℝ → ℂ) {a b : ℝ} (hs : Function.support g ⊆ Icc a b) (L : ℝ) :
    Function.support (fun x=>g (-x-L)) ⊆ Icc (-b-L) (-a-L) := by
  intro x hx
  obtain ⟨h1,h2⟩ := hs hx
  constructor <;> linarith

/-- Fourier identity for an actual translated reflection of two compact smooth functions. -/
lemma integral_reflection (g h : ℝ → ℂ) (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h)
    {a b c d : ℝ} (hgs : Function.support g ⊆ Icc a b) (hhs : Function.support h ⊆ Icc c d) (L : ℝ) :
    (∫ x, h x*conj (g (-x-L)))=
      ∫ ξ, (𝓕 h ξ*conj (𝓕 g (-ξ)))*conj (phase L ξ) := by
  have hr : ContDiff ℝ ∞ (fun x=>g (-x-L)) := hg.comp (contDiff_id.neg.sub contDiff_const)
  rw [←CompactFourierPairing.integral_pair h (fun x=>g (-x-L)) hh hr hhs (support_reflection g hgs L)]
  apply integral_congr_ae
  filter_upwards [] with ξ
  rw [fourier_reflection,map_mul]
  ring

/-- Exponential tilt for a fixed right-half-plane Mellin contour. -/
@[expose] def tilt (g : ℝ → ℂ) (α x : ℝ) : ℂ := (Real.exp (-α*x):ℂ)*g x

lemma smooth_tilt (g : ℝ → ℂ) (hg : ContDiff ℝ ∞ g) (α : ℝ) : ContDiff ℝ ∞ (tilt g α) := by
  unfold tilt
  exact (Complex.ofRealCLM.contDiff.comp (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))).mul hg

lemma support_tilt (g : ℝ → ℂ) (α : ℝ) : Function.support (tilt g α) ⊆ Function.support g := by
  intro x hx hg
  exact hx (by simp [tilt,hg])

/-- The literal reflected Fourier pairing, with no bounded scattering operator assumed. -/
@[expose] def spectralPair (g h : ℝ → ℂ) (α ξ : ℝ) : ℂ :=
  𝓕 (tilt h α) ξ * conj (𝓕 (tilt g α) (-ξ))

lemma integrable_spectralPair (g h : ℝ → ℂ) (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h)
    {a b c d : ℝ} (hgs : Function.support g ⊆ Icc a b) (hhs : Function.support h ⊆ Icc c d) (α : ℝ) :
    Integrable (spectralPair g h α) :=
  CompactFourierPairing.integrable_reflected_pair _ _ (smooth_tilt h hh α) (smooth_tilt g hg α)
    ((support_tilt h α).trans hhs) ((support_tilt g α).trans hgs)

lemma tilt_reflection (g h : ℝ → ℂ) (α L x : ℝ) :
    h x*conj (g (-x-L))=(Real.exp (-α*L):ℂ)*(tilt h α x*conj (tilt g α (-x-L))) := by
  simp only [tilt,map_mul,Complex.conj_ofReal]
  have he : (Real.exp (-α*L):ℂ)*(Real.exp (-α*x):ℂ)*(Real.exp (-α*(-x-L)):ℂ)=1 := by
    rw [←Complex.ofReal_mul,←Complex.ofReal_mul,←Real.exp_add,←Real.exp_add,
      show -α*L+-α*x+-α*(-x-L)=0 by ring,Real.exp_zero,Complex.ofReal_one]
  calc
    _ = 1*(h x*conj (g (-x-L))) := by ring
    _ = _ := by rw [←he]; ring

/-- Compact reflected pairing on any real exponential contour, with the exact phase sign. -/
theorem tilted_integral_reflection (g h : ℝ → ℂ) (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h)
    {a b c d : ℝ} (hgs : Function.support g ⊆ Icc a b) (hhs : Function.support h ⊆ Icc c d) (α L : ℝ) :
    (∫ x, h x*conj (g (-x-L)))=(Real.exp (-α*L):ℂ)*
      ∫ ξ, spectralPair g h α ξ*conj (phase L ξ) := by
  conv_lhs => arg 2; ext x; rw [tilt_reflection g h α L x]
  rw [integral_const_mul,integral_reflection _ _ (smooth_tilt g hg α) (smooth_tilt h hh α)
    ((support_tilt g α).trans hgs) ((support_tilt h α).trans hhs)]
  rfl

end DirichletWeylBound.ReflectedFourierPair
