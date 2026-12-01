module

public import LeanEval.DirichletWeyl.WeylBoundDraft.KLWholelineIConnection

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.KLAbsoluteIConnection
open Complex Set MeasureTheory

/-- True I-order integrability justifies the K/I whole-line formula without weighted Schwartz data. -/
theorem synthesis_eq_I (h : ℝ→ℂ) (he : Function.Even h) {x : ℝ} (hx : 0<x)
    (hi : Integrable (fun t : ℝ => h t*(t:ℂ)*BesselI.besseli (I*t) x)) :
    KLCompactIsometry.synthesis h x=(I/Real.pi:ℂ)*
      ∫t : ℝ,h t*(t:ℂ)*BesselI.besseli (I*t) x := by
  let f : ℝ→ℂ := fun t => h t*(t:ℂ)*BesselI.besseli (I*t) x
  let g : ℝ→ℂ := fun t => h t*(t:ℂ)*BesselI.besseli (-(I*t)) x
  let k : ℝ→ℂ := fun t => h t*(t:ℂ)*(Real.sinh (Real.pi*t):ℂ)*BesselK.K (I*t) x
  have heq (t : ℝ) : g t= -f (-t) := by
    dsimp [g,f]
    rw [he]
    simp only [ofReal_neg,mul_neg,neg_mul,neg_neg]
  have hg : Integrable g := hi.comp_neg.neg.congr (Filter.Eventually.of_forall fun t => (heq t).symm)
  have hgint : (∫t : ℝ,g t)= -(∫t : ℝ,f t) := by
    simp_rw [heq]
    rw [integral_neg,integral_neg_eq_self]
  have hki : Integrable k := ((hg.sub hi).const_mul ((Real.pi:ℂ)/(2*I))).congr
    (Filter.Eventually.of_forall fun t => (KLWholelineIConnection.weighted_connection h t hx).symm)
  have hek (t : ℝ) : k (-t)=k t := by
    simp only [k,he t,ofReal_neg,mul_neg,Real.sinh_neg,neg_mul,BesselK.K_neg_order,neg_neg]
  have hn := integral_comp_neg_Ioi 0 k
  simp only [neg_zero] at hn
  simp_rw [hek] at hn
  have hs := integral_add_compl (s:=Ioi (0:ℝ)) measurableSet_Ioi hki
  rw [compl_Ioi,←hn] at hs
  have hw : KLCompactIsometry.synthesis h x=(1/Real.pi^2:ℂ)*(∫t:ℝ,k t) := by
    rw [KLCompactIsometry.synthesis,←hs]
    have hp : (∫t : ℝ in Ioi 0,h t*BesselK.K (I*t) x*(KLSpectralPacketLimit.weight t:ℂ))=
        ∫t : ℝ in Ioi 0,k t := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t ht
      dsimp [k,KLSpectralPacketLimit.weight]
      push_cast
      ring
    rw [hp]
    ring
  rw [hw]
  simp_rw [k,KLWholelineIConnection.weighted_connection h _ hx]
  rw [integral_const_mul,integral_sub hg hi]
  change (1/Real.pi^2:ℂ)*((Real.pi:ℂ)/(2*I)*((∫t : ℝ,g t)-(∫t : ℝ,f t)))=_
  rw [hgint]
  have hp : (Real.pi:ℂ)≠0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp
  linear_combination -2*(∫t : ℝ,f t)*Complex.I_sq

end DirichletWeylBound.KLAbsoluteIConnection
