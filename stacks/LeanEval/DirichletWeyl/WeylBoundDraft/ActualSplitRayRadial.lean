module

public import LeanEval.DirichletWeyl.WeylBoundDraft.ActualSplitRayMoments
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.ActualSplitRayRadial
open Complex UpperHalfPlane MeasureTheory Set Filter
open EffectiveNebentypus AutomorphicLaplacian ActualSplitRaySmooth ActualSplitRayDomination
open ActualSplitRayMoments OriginalGaussTwistMixedJets EisensteinSpatialKernel
open scoped ContDiff Topology
variable {q : ℕ} [NeZero q]
variable (χ : DirichletCharacter ℂ q) (u : Domain (character χ) (norm_character χ)) (lam : ℝ)
  (he : laplacian (character χ) (norm_character χ) u=(lam:ℂ) • u.val)
  (hc : u.val∈CuspidalZeroModeClosed.closedSubmodule χ)

/-- True radial derivative of the original angular profile. -/
def radialFirst (t s : ℝ) : ℂ := gradient
  (pulledJet χ u lam he hc 1 0 t s) (pulledJet χ u lam he hc 0 1 t s) (direction q s)

def radialSecond (t s : ℝ) : ℂ :=
  ((direction q s).1:ℂ)^2*pulledJet χ u lam he hc 2 0 t s+
    2*((direction q s).1:ℂ)*((direction q s).2:ℂ)*pulledJet χ u lam he hc 1 1 t s+
    ((direction q s).2:ℂ)^2*pulledJet χ u lam he hc 0 2 t s

lemma hasDerivAt_pulledJet_radial (h k : ℕ) {t : ℝ} (ht : 0<t) (s : ℝ) :
    HasDerivAt (fun t=>pulledJet χ u lam he hc h k t s)
      (gradient (pulledJet χ u lam he hc (h+1) k t s) (pulledJet χ u lam he hc h (k+1) t s)
        (direction q s)) t := by
  have H := (hasFDerivAt_jet χ u lam he hc h k
    (show 0<(t • direction q s).2 from mul_pos ht (direction_im_pos (q:=q) s))).comp_hasDerivAt t
      ((hasDerivAt_id t).smul_const (direction q s))
  have hfun : (jet χ u lam he hc h k ∘ fun y : ℝ=>id y • direction q s)=
      (fun t=>pulledJet χ u lam he hc h k t s) := by funext t;rfl
  rw [hfun] at H
  simpa only [one_smul] using! H

lemma hasDerivAt_radialFirst {t : ℝ} (ht : 0<t) (s : ℝ) :
    HasDerivAt (fun t=>radialFirst χ u lam he hc t s) (radialSecond χ u lam he hc t s) t := by
  have H := ((hasDerivAt_pulledJet_radial χ u lam he hc 1 0 ht s).const_mul ((direction q s).1:ℂ)).add
    ((hasDerivAt_pulledJet_radial χ u lam he hc 0 1 ht s).const_mul ((direction q s).2:ℂ))
  have hf : (fun t=>radialFirst χ u lam he hc t s) = fun t =>
      ((direction q s).1:ℂ) * pulledJet χ u lam he hc 1 0 t s +
        ((direction q s).2:ℂ) * pulledJet χ u lam he hc 0 1 t s := by
    funext v
    exact gradient_apply _ _ _
  rw [hf]
  refine H.congr_deriv ?_
  simp only [radialSecond,gradient_apply]
  ring

lemma hasDerivAt_radialFlux {t : ℝ} (ht : 0<t) (s : ℝ) :
    HasDerivAt (fun t : ℝ=>(t:ℂ)*radialFirst χ u lam he hc t s)
      (radialFirst χ u lam he hc t s+(t:ℂ)*radialSecond χ u lam he hc t s) t := by
  have H := (Complex.ofRealCLM.hasDerivAt (x:=t)).mul (hasDerivAt_radialFirst χ u lam he hc ht s)
  change HasDerivAt (fun t : ℝ=>(t:ℂ)*radialFirst χ u lam he hc t s)
    (1*radialFirst χ u lam he hc t s+(t:ℂ)*radialSecond χ u lam he hc t s) t at H
  simpa only [one_mul] using H

lemma integrableOn_power_pulledJet (n h k : ℕ) (s : ℝ) :
    IntegrableOn (fun t : ℝ=>(t:ℂ)^n*pulledJet χ u lam he hc h k t s) (Ioi 1) := by
  apply (integrableOn_weightedJet χ u lam he hc (n+1) h k s).congr_fun _ measurableSet_Ioi
  intro t ht
  dsimp only
  rw [tailJet,pow_succ]
  have ht' : (t:ℂ)≠0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (lt_trans zero_lt_one ht))
  field_simp

lemma tendsto_power_pulledJet (n h k : ℕ) (s : ℝ) :
    Tendsto (fun t : ℝ=>(t:ℂ)^n*pulledJet χ u lam he hc h k t s) atTop (𝓝 0) := by
  obtain ⟨c,B,hc',hB,hbound⟩ := norm_pulledJet_exp_decay χ u lam he hc h k (isCompact_singleton (x:=s))
  have H := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (n:ℝ) c hc').const_mul B
  simp only [mul_zero,Real.rpow_natCast] at H
  apply squeeze_zero_norm' _ H
  filter_upwards [eventually_ge_atTop (1:ℝ)] with t ht
  rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (lt_of_lt_of_le zero_lt_one ht)]
  calc
    _≤t^n*(B*Real.exp (-c*t)) :=
      mul_le_mul_of_nonneg_left (hbound s (mem_singleton s) t ht) (by positivity)
    _=B*(t^n*Real.exp (-c*t)) := by ring

lemma tendsto_radialFlux (s : ℝ) :
    Tendsto (fun t : ℝ=>(t:ℂ)*radialFirst χ u lam he hc t s) atTop (𝓝 0) := by
  have H := ((tendsto_power_pulledJet χ u lam he hc 1 1 0 s).const_mul ((direction q s).1:ℂ)).add
    ((tendsto_power_pulledJet χ u lam he hc 1 0 1 s).const_mul ((direction q s).2:ℂ))
  simp only [mul_zero,add_zero,pow_one] at H
  convert H using 1
  funext t
  simp only [radialFirst,gradient_apply]
  ring

lemma radialFirst_one (hR : OriginalReflection.operator χ u.val=u.val) (s : ℝ) :
    radialFirst χ u lam he hc 1 s=0 := by
  have H := hasDerivAt_pulledJet_radial χ u lam he hc 0 0 zero_lt_one s
  change HasDerivAt (fun t=>pulledJet χ u lam he hc 0 0 t s) (radialFirst χ u lam he hc 1 s) 1 at H
  have H1 : HasDerivAt (fun t=>pulledJet χ u lam he hc 0 0 t s)
      (radialFirst χ u lam he hc 1 s) ((1:ℝ)⁻¹) := by simpa only [inv_one] using H
  have Hin := H1.scomp 1 (hasDerivAt_inv (by norm_num : (1:ℝ)≠0))
  have heq : (fun t : ℝ=>pulledJet χ u lam he hc 0 0 (t⁻¹) s)=ᶠ[𝓝 1]
      (fun t=>pulledJet χ u lam he hc 0 0 t s) := by
    filter_upwards [Ioi_mem_nhds zero_lt_one] with t ht
    rw [pulledJet_zero χ u lam he hc s (inv_pos.mpr ht),pulledJet_zero χ u lam he hc s ht]
    have Hi := ActualSplitRayTail.profile_inversion χ u lam he hc hR s ht
    rw [one_div] at Hi
    exact Hi
  simp only [Function.comp_def,inv_one,one_pow] at Hin
  have Hsame := Hin.congr_of_eventuallyEq heq.symm
  have hh := Hsame.unique H
  norm_num at hh
  linear_combination -hh/2

lemma integrableOn_radialFluxDerivative (s : ℝ) :
    IntegrableOn (fun t : ℝ=>radialFirst χ u lam he hc t s+(t:ℂ)*radialSecond χ u lam he hc t s) (Ioi 1) := by
  have H := (((integrableOn_power_pulledJet χ u lam he hc 0 1 0 s).const_mul ((direction q s).1:ℂ)).add
    ((integrableOn_power_pulledJet χ u lam he hc 0 0 1 s).const_mul ((direction q s).2:ℂ))).add
    ((((integrableOn_power_pulledJet χ u lam he hc 1 2 0 s).const_mul (((direction q s).1:ℂ)^2)).add
      ((integrableOn_power_pulledJet χ u lam he hc 1 1 1 s).const_mul (2*((direction q s).1:ℂ)*((direction q s).2:ℂ)))).add
      ((integrableOn_power_pulledJet χ u lam he hc 1 0 2 s).const_mul (((direction q s).2:ℂ)^2)))
  apply H.congr
  filter_upwards with t
  simp only [Pi.add_apply,radialFirst,radialSecond,gradient_apply,pow_zero,one_mul,pow_one]
  ring

/-- Both actual radial boundary terms vanish, so the full radial divergence has integral zero. -/
lemma integral_radialFluxDerivative (hR : OriginalReflection.operator χ u.val=u.val) (s : ℝ) :
    (∫t : ℝ in Ioi 1,radialFirst χ u lam he hc t s+(t:ℂ)*radialSecond χ u lam he hc t s)=0 := by
  have H := integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun t ht=>hasDerivAt_radialFlux χ u lam he hc (lt_of_lt_of_le zero_lt_one ht) s)
    (integrableOn_radialFluxDerivative χ u lam he hc s) (tendsto_radialFlux χ u lam he hc s)
  simpa only [radialFirst_one χ u lam he hc hR s,mul_zero,sub_zero] using H

end DirichletWeylBound.ActualSplitRayRadial
