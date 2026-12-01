module

public import LeanEval.DirichletWeyl.WeylBoundDraft.KLWholelineFourier
public import LeanEval.DirichletWeyl.WeylBoundDraft.BesselIKConnection

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.KLWholelineIConnection
open Complex MeasureTheory Set
open scoped SchwartzMap

/-- The original positive-axis normalization expressed as a genuine whole-line integral. -/
lemma synthesis_eq_wholeline (h : ℝ→ℂ) (he : Function.Even h) (W : 𝓢(ℝ,ℂ))
    (hW : ∀t, W t=h t*(KLSpectralPacketLimit.weight t:ℂ)) {x : ℝ} (hx : 0<x) :
    KLCompactIsometry.synthesis h x=(1/Real.pi^2:ℂ)*
      ∫t : ℝ,h t*(t:ℂ)*(Real.sinh (Real.pi*t):ℂ)*BesselK.K (I*t) x := by
  have hp := KLWholelineFourier.packet_eq_twice_positive W (KLWholelineFourier.weighted_even he W hW) hx
  have hi : (∫t : ℝ in Ioi 0,h t*BesselK.K (I*t) x*(KLSpectralPacketLimit.weight t:ℂ)) =
      ∫t : ℝ in Ioi 0,W t*BesselK.K (I*t) x := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    dsimp only
    rw [hW]
    ring
  have hf : (∫t : ℝ,h t*(t:ℂ)*(Real.sinh (Real.pi*t):ℂ)*BesselK.K (I*t) x)=
      KLPacketFubini.packet W x := by
    unfold KLPacketFubini.packet
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro t
    dsimp only
    rw [hW,KLSpectralPacketLimit.weight]
    push_cast
    ring
  rw [KLCompactIsometry.synthesis,hi,hf,hp]
  ring

/-- K/I connection with no division by the spectral variable or its hyperbolic sine. -/
lemma weighted_connection (h : ℝ→ℂ) (t : ℝ) {x : ℝ} (hx : 0<x) :
    h t*(t:ℂ)*(Real.sinh (Real.pi*t):ℂ)*BesselK.K (I*t) x=
      (Real.pi:ℂ)/(2*I)*(h t*(t:ℂ)*BesselI.besseli (-(I*t)) x-
        h t*(t:ℂ)*BesselI.besseli (I*t) x) := by
  have hconn := BesselIKConnection.connection (ν:=I*(t:ℂ)) (by simp) (by simp) hx
  have hs : Complex.sin ((Real.pi:ℂ)*(I*(t:ℂ)))=I*(Real.sinh (Real.pi*t):ℂ) := by
    rw [show (Real.pi:ℂ)*(I*(t:ℂ))=((Real.pi*t:ℝ):ℂ)*I by push_cast;ring,
      Complex.sin_mul_I,←Complex.ofReal_sinh]
    ring
  rw [hs] at hconn
  rw [div_mul_eq_mul_div]
  apply (eq_div_iff (mul_ne_zero (by norm_num : (2:ℂ)≠0) I_ne_zero)).mpr
  convert congrArg (fun w : ℂ => h t*(t:ℂ)*w) hconn using 1 <;> ring

/-- Exact I-Bessel representation of even whole-line KL synthesis. -/
theorem synthesis_eq_I (h : ℝ→ℂ) (he : Function.Even h) (W : 𝓢(ℝ,ℂ))
    (hW : ∀t, W t=h t*(KLSpectralPacketLimit.weight t:ℂ)) {x : ℝ} (hx : 0<x)
    (hi : Integrable (fun t : ℝ => h t*(t:ℂ)*BesselI.besseli (I*t) x)) :
    KLCompactIsometry.synthesis h x=(I/Real.pi:ℂ)*
      ∫t : ℝ,h t*(t:ℂ)*BesselI.besseli (I*t) x := by
  let f : ℝ→ℂ := fun t => h t*(t:ℂ)*BesselI.besseli (I*t) x
  let g : ℝ→ℂ := fun t => h t*(t:ℂ)*BesselI.besseli (-(I*t)) x
  have heq (t : ℝ) : g t= -f (-t) := by
    dsimp [g,f]
    rw [he]
    simp only [ofReal_neg,mul_neg,neg_mul,neg_neg]
  have hg : Integrable g := hi.comp_neg.neg.congr (Filter.Eventually.of_forall fun t => (heq t).symm)
  have hgint : (∫t : ℝ,g t)= -(∫t : ℝ,f t) := by
    simp_rw [heq]
    rw [integral_neg,integral_neg_eq_self]
  rw [synthesis_eq_wholeline h he W hW hx]
  simp_rw [weighted_connection h _ hx]
  rw [integral_const_mul,integral_sub hg hi]
  change (1/Real.pi^2:ℂ)*((Real.pi:ℂ)/(2*I)*((∫t : ℝ,g t)-(∫t : ℝ,f t)))=_
  rw [hgint]
  have hp : (Real.pi:ℂ)≠0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp
  linear_combination -2*(∫t : ℝ,f t)*Complex.I_sq

end DirichletWeylBound.KLWholelineIConnection
