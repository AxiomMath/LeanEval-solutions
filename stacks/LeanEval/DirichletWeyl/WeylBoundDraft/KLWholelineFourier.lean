module

public import LeanEval.DirichletWeyl.WeylBoundDraft.KLPacketFourier
public import LeanEval.DirichletWeyl.WeylBoundDraft.LogCoshSchwartz

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.KLWholelineFourier
open Complex Set MeasureTheory
open scoped SchwartzMap FourierTransform ContDiff

lemma weight_even (t : ℝ) : KLSpectralPacketLimit.weight (-t) = KLSpectralPacketLimit.weight t := by
  simp [KLSpectralPacketLimit.weight]

lemma weighted_even {h : ℝ → ℂ} (he : Function.Even h) (W : 𝓢(ℝ,ℂ))
    (hW : ∀t, W t=h t*(KLSpectralPacketLimit.weight t:ℂ)) : Function.Even W := by
  intro t
  rw [hW, hW, he, weight_even]

lemma weighted_zero (h : ℝ → ℂ) (W : 𝓢(ℝ,ℂ))
    (hW : ∀t, W t=h t*(KLSpectralPacketLimit.weight t:ℂ)) : W 0=0 := by
  simp [hW, KLSpectralPacketLimit.weight]

lemma integrable_packet (W : 𝓢(ℝ,ℂ)) {x : ℝ} (hx : 0<x) :
    Integrable (fun t : ℝ => W t*BesselK.K (I*t) x) := by
  apply (W.integrable.norm.mul_const ‖BesselK.K 0 x‖).mono'
    (W.continuous.mul ((BesselK.differentiable_K_order hx).continuous.comp (by fun_prop))).aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro t
  change ‖W t*BesselK.K (I*t) x‖ ≤ ‖W t‖*‖BesselK.K 0 x‖
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (KLSpatialKernel.norm_K_le_zero t hx) (norm_nonneg _)

theorem integrable_synthesis (h : ℝ → ℂ) (W : 𝓢(ℝ,ℂ))
    (hW : ∀t, W t=h t*(KLSpectralPacketLimit.weight t:ℂ)) {x : ℝ} (hx : 0<x) :
    IntegrableOn (fun t : ℝ => h t*BesselK.K (I*t) x*(KLSpectralPacketLimit.weight t:ℂ)) (Ioi 0) := by
  apply (integrable_packet W hx).integrableOn.congr
  apply Filter.Eventually.of_forall
  intro t
  dsimp only
  rw [hW]
  ring

lemma packet_eq_twice_positive (W : 𝓢(ℝ,ℂ)) (he : Function.Even W) {x : ℝ} (hx : 0<x) :
    KLPacketFubini.packet W x = (2:ℂ)*∫t:ℝ in Ioi 0,W t*BesselK.K (I*t) x := by
  let f : ℝ → ℂ := fun t => W t*BesselK.K (I*t) x
  have hef (t : ℝ) : f (-t)=f t := by
    simp only [f, he t, Complex.ofReal_neg, mul_neg, BesselK.K_neg_order]
  have hn := integral_comp_neg_Ioi 0 f
  simp only [neg_zero] at hn
  simp_rw [hef] at hn
  have hs := integral_add_compl (s := Ioi (0:ℝ)) measurableSet_Ioi (integrable_packet W hx)
  change (∫t in Ioi 0,f t)+(∫t in (Ioi 0)ᶜ,f t)=∫t:ℝ,f t at hs
  rw [compl_Ioi, ←hn] at hs
  change (∫t:ℝ,f t)=(2:ℂ)*∫t in Ioi 0,f t
  rw [←hs]
  ring

/-- The positive-axis normalization becomes 1/pi for the actual even whole-line packet. -/
theorem synthesis_eq (h : ℝ → ℂ) (he : Function.Even h) (W : 𝓢(ℝ,ℂ))
    (hW : ∀t, W t=h t*(KLSpectralPacketLimit.weight t:ℂ)) {x : ℝ} (hx : 0<x) :
    KLCompactIsometry.synthesis h x = (1/Real.pi:ℂ)*
      SchwartzCoshCancellation.laplace (2*Real.pi) (𝓕⁻ W) x := by
  have hp := packet_eq_twice_positive W (weighted_even he W hW) hx
  rw [KLPacketFourier.packet_eq W hx] at hp
  have hi : (∫t:ℝ in Ioi 0,h t*BesselK.K (I*t) x*(KLSpectralPacketLimit.weight t:ℂ)) =
      ∫t:ℝ in Ioi 0,W t*BesselK.K (I*t) x := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    dsimp only
    rw [hW]
    ring
  unfold KLCompactIsometry.synthesis
  rw [hi]
  unfold SchwartzCoshCancellation.laplace
  field_simp
  simp only [neg_mul] at hp ⊢
  linear_combination -hp

lemma inverse_integral_zero (h : ℝ → ℂ) (W : 𝓢(ℝ,ℂ))
    (hW : ∀t, W t=h t*(KLSpectralPacketLimit.weight t:ℂ)) : (∫u:ℝ,(𝓕⁻ W) u)=0 := by
  rw [KLPacketFourier.integral_inverse, weighted_zero h W hW]

/-- The actual noncompact even spectral packet has a genuine logarithmic Schwartz profile. -/
def profile (h : ℝ → ℂ) (W : 𝓢(ℝ,ℂ))
    (hW : ∀t, W t=h t*(KLSpectralPacketLimit.weight t:ℂ)) : 𝓢(ℝ,ℂ) :=
  (1/Real.pi:ℂ) • LogCoshSchwartz.profile (by positivity : 0≤2*Real.pi)
    (𝓕⁻ W) (inverse_integral_zero h W hW)

theorem profile_apply (h : ℝ → ℂ) (he : Function.Even h) (W : 𝓢(ℝ,ℂ))
    (hW : ∀t, W t=h t*(KLSpectralPacketLimit.weight t:ℂ)) (r : ℝ) :
    profile h W hW r = KLCompactIsometry.synthesis h (Real.exp r) := by
  rw [synthesis_eq h he W hW (Real.exp_pos r)]
  change (1/Real.pi:ℂ)*LogCoshSchwartz.profile _ _ _ r = _
  rw [LogCoshSchwartz.profile_apply]

lemma profile_log (h : ℝ → ℂ) (he : Function.Even h) (W : 𝓢(ℝ,ℂ))
    (hW : ∀t, W t=h t*(KLSpectralPacketLimit.weight t:ℂ)) {x : ℝ} (hx : 0<x) :
    profile h W hW (Real.log x)=KLCompactIsometry.synthesis h x := by
  rw [profile_apply h he W hW, Real.exp_log hx]

end DirichletWeylBound.KLWholelineFourier
