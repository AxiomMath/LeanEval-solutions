module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortSeedBounds
public import LeanEval.DirichletWeyl.WeylBoundDraft.PositiveAxisLogMoment
public import LeanEval.DirichletWeyl.WeylBoundDraft.KLComplexForward
public import LeanEval.DirichletWeyl.WeylBoundDraft.KLIntegrableForward
public import LeanEval.DirichletWeyl.WeylBoundDraft.KLHilbertCompactAPI
public import LeanEval.DirichletWeyl.WeylBoundDraft.KLPointwiseInversion

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AdmissibleShortInversion
open Complex Set MeasureTheory PositiveWeightedL2Core KLHilbertMeasures KLHilbertIsometry
open AdmissibleShortSynthesis

lemma continuous_seed {T Δ : ℝ} (hΔ : 1≤Δ) (hT : Δ^2≤T) :
    ContinuousOn (seed T Δ) (Ioi 0) :=
  continuousOn_iff_continuous_domRestrict.mpr (AdmissibleShortSynthesis.continuous_seed hΔ hT)

lemma spatial_moment {T Δ : ℝ} (hΔ : 1≤Δ) (hT : Δ^2≤T) :
    IntegrableOn (fun x : ℝ => ‖seed T Δ x‖/x^2) (Ioi 0) := by
  obtain ⟨A,B,hA,hB,hs,hl⟩ := AdmissibleShortSeedBounds.exists_global_bounds hΔ hT
  exact PositiveAxisLogMoment.integrable_moment (continuous_seed hΔ hT) hA.le hB.le hs hl

lemma integrable_majorant {T Δ : ℝ} (hΔ : 1≤Δ) (hT : Δ^2≤T) :
    Integrable (fun x : Positive => ‖seed T Δ x‖*‖BesselK.K 0 x‖) spatial := by
  rw [integrable_spatial (fun x : ℝ => ‖seed T Δ x‖*‖BesselK.K 0 x‖)]
  have hc : ContinuousOn (fun x : ℝ => spatialWeight x*(‖seed T Δ x‖*‖BesselK.K 0 x‖)) (Ioi 0) :=
    (continuousOn_const.div continuousOn_id (fun x hx => hx.ne')).mul
      ((continuous_seed hΔ hT).norm.mul (BesselK.differentiableOn_K_x 0).continuousOn.norm)
  apply ((spatial_moment hΔ hT).const_mul 2).mono' (hc.aestronglyMeasurable measurableSet_Ioi)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  change 0<x at hx
  change ‖(1/x)*(‖seed T Δ x‖*‖BesselK.K 0 x‖)‖≤2*(‖seed T Δ x‖/x^2)
  rw [Real.norm_of_nonneg (by positivity)]
  calc
    _ ≤ (1/x)*(‖seed T Δ x‖*(2/x)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (KLComplexOrderBound.norm_K_le (ν:=0) (by norm_num) hx) (norm_nonneg _)) (by positivity)
    _ = _ := by ring

lemma continuous_forward {T Δ : ℝ} (hΔ : 1≤Δ) (hT : Δ^2≤T) :
    Continuous (KLHilbertCompactAPI.forwardIntegral (seed T Δ)) := by
  have h:=KLIntegrableForward.continuous_raw (AdmissibleShortSynthesis.continuous_seed hΔ hT)
    (integrable_majorant hΔ hT)
  have he : KLHilbertCompactAPI.forwardIntegral (seed T Δ)=
      KLIntegrableForward.raw (fun x : Positive => seed T Δ x) :=
    funext (fun t => (KLIntegrableForward.raw_eq_integral (seed T Δ) t).symm)
  rw [he]
  exact h

lemma inversion_ae {T Δ : ℝ} (hΔ : 1≤Δ) (hT : Δ^2≤T) :
    (fun t : Positive => KLHilbertCompactAPI.forwardIntegral (seed T Δ) t)=ᵐ[spectral]
      (fun t => AdmissibleShortRoot.root T Δ (t:ℝ)) := by
  have h:=KLIntegrableForward.forward_ae (AdmissibleShortSynthesis.continuous_seed hΔ hT)
    (integrable_majorant hΔ hT) (embedding (AdmissibleShortL2.vector T Δ hΔ hT)) (embedding_ae hΔ hT)
  rw [forward_embedding] at h
  filter_upwards [h,AdmissibleShortL2.vector_ae T Δ hΔ hT] with t ht hv
  exact (KLIntegrableForward.raw_eq_integral (seed T Δ) t).symm.trans (ht.symm.trans hv)

lemma inversion_pos {T Δ t : ℝ} (hΔ : 1≤Δ) (hT : Δ^2≤T) (ht : 0<t) :
    KLHilbertCompactAPI.forwardIntegral (seed T Δ) t=AdmissibleShortRoot.root T Δ (t:ℂ) := by
  have h:=Measure.eq_of_ae_eq (inversion_ae hΔ hT)
    ((continuous_forward hΔ hT).comp continuous_subtype_val)
    ((AdmissibleShortRoot.continuous_real T Δ).comp continuous_subtype_val)
  exact congrFun h ⟨t,ht⟩

lemma inversion_nonneg {T Δ t : ℝ} (hΔ : 1≤Δ) (hT : Δ^2≤T) (ht : 0≤t) :
    KLHilbertCompactAPI.forwardIntegral (seed T Δ) t=AdmissibleShortRoot.root T Δ (t:ℂ) := by
  have h : EqOn (KLHilbertCompactAPI.forwardIntegral (seed T Δ))
      (fun t : ℝ => AdmissibleShortRoot.root T Δ (t:ℂ)) (Ioi 0) := fun t ht => inversion_pos hΔ hT ht
  exact h.closure (continuous_forward hΔ hT) (AdmissibleShortRoot.continuous_real T Δ)
    (by simpa only [closure_Ioi,mem_Ici] using ht)

lemma inversion_real {T Δ : ℝ} (hΔ : 1≤Δ) (hT : Δ^2≤T) (t : ℝ) :
    KLComplexForward.value (seed T Δ) (t:ℂ)=AdmissibleShortRoot.root T Δ (t:ℂ) := by
  change KLHilbertCompactAPI.forwardIntegral (seed T Δ) t=_
  by_cases ht : 0≤t
  · exact inversion_nonneg hΔ hT ht
  · have he : KLHilbertCompactAPI.forwardIntegral (seed T Δ) t=
        KLHilbertCompactAPI.forwardIntegral (seed T Δ) (-t) := by
      simp only [KLHilbertCompactAPI.forwardIntegral,ofReal_neg,mul_neg,BesselK.K_neg_order]
    rw [he,inversion_nonneg hΔ hT (by linarith),ofReal_neg,AdmissibleShortRoot.even]

/-- Actual exceptional-strip inversion follows from the identity theorem and a proved spatial moment. -/
lemma inversion {T Δ : ℝ} (hΔ : 1≤Δ) (hT : Δ^2≤T) {z : ℂ} (hz : |z.im|<1) :
    KLComplexForward.value (seed T Δ) z=AdmissibleShortRoot.root T Δ z := by
  apply KLComplexForward.eqOn_of_real (continuous_seed hΔ hT) (spatial_moment hΔ hT)
    _ (inversion_real hΔ hT) hz
  intro w hw
  change |w.im|<1 at hw
  exact (AdmissibleShortRoot.holomorphic hΔ T).analyticAt (LowTestGammaProduct.isOpen_strip.mem_nhds
    (show w∈LowTestGammaProduct.strip from hw.trans (by norm_num : (1:ℝ)<3/2)))

lemma integrable_forward {T Δ : ℝ} (hΔ : 1≤Δ) (hT : Δ^2≤T) {z : ℂ} (hz : |z.im|<1) :
    IntegrableOn (fun x : ℝ => seed T Δ x*BesselK.K (I*z) x/(x:ℂ)) (Ioi 0) :=
  KLComplexForward.integrable (continuous_seed hΔ hT) (spatial_moment hΔ hT) hz

end DirichletWeylBound.AdmissibleShortInversion
