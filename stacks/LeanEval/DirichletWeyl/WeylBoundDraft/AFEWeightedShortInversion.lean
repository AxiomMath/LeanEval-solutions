module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AFEWeightedShortSeedBounds

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AFEWeightedShortInversion
open Complex Set MeasureTheory PositiveWeightedL2Core KLHilbertMeasures KLHilbertIsometry
open AFEWeightedShortSynthesis

variable {q : ℕ} (χ : DirichletCharacter ℂ q) (j : ℕ) (hj : 1≤j) (ξ : ℝ) (hξ : 0<ξ)

include hj hξ in
lemma continuous_seed {T Δ : ℝ} (hΔ : 1≤Δ) (hT : Δ^2≤T) :
    ContinuousOn (seed T Δ χ j ξ) (Ioi 0) :=
  continuousOn_iff_continuous_domRestrict.mpr (AFEWeightedShortSynthesis.continuous_seed T Δ hΔ hT χ j hj ξ hξ)

include hj hξ in
lemma spatial_moment {T Δ : ℝ} (hΔ : 1≤Δ) (hT : Δ^2≤T) :
    IntegrableOn (fun x : ℝ => ‖seed T Δ χ j ξ x‖/x^2) (Ioi 0) := by
  obtain ⟨A,B,hA,hB,hs,hl⟩ := AFEWeightedShortSeedBounds.exists_global_bounds χ j hj ξ hξ hΔ hT
  exact PositiveAxisLogMoment.integrable_moment (continuous_seed χ j hj ξ hξ hΔ hT) hA.le hB.le hs hl

include hj hξ in
lemma integrable_majorant {T Δ : ℝ} (hΔ : 1≤Δ) (hT : Δ^2≤T) :
    Integrable (fun x : Positive => ‖seed T Δ χ j ξ x‖*‖BesselK.K 0 x‖) spatial := by
  rw [integrable_spatial (fun x : ℝ => ‖seed T Δ χ j ξ x‖*‖BesselK.K 0 x‖)]
  have hc : ContinuousOn (fun x : ℝ => spatialWeight x*(‖seed T Δ χ j ξ x‖*‖BesselK.K 0 x‖)) (Ioi 0) :=
    (continuousOn_const.div continuousOn_id (fun x hx => hx.ne')).mul
      ((continuous_seed χ j hj ξ hξ hΔ hT).norm.mul (BesselK.differentiableOn_K_x 0).continuousOn.norm)
  apply ((spatial_moment χ j hj ξ hξ hΔ hT).const_mul 2).mono' (hc.aestronglyMeasurable measurableSet_Ioi)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  change 0<x at hx
  change ‖(1/x)*(‖seed T Δ χ j ξ x‖*‖BesselK.K 0 x‖)‖≤2*(‖seed T Δ χ j ξ x‖/x^2)
  rw [Real.norm_of_nonneg (by positivity)]
  calc
    _ ≤ (1/x)*(‖seed T Δ χ j ξ x‖*(2/x)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (KLComplexOrderBound.norm_K_le (ν:=0) (by norm_num) hx) (norm_nonneg _)) (by positivity)
    _ = _ := by ring

include hj hξ in
lemma continuous_forward {T Δ : ℝ} (hΔ : 1≤Δ) (hT : Δ^2≤T) :
    Continuous (KLHilbertCompactAPI.forwardIntegral (seed T Δ χ j ξ)) := by
  have h:=KLIntegrableForward.continuous_raw (AFEWeightedShortSynthesis.continuous_seed T Δ hΔ hT χ j hj ξ hξ)
    (integrable_majorant χ j hj ξ hξ hΔ hT)
  have he : KLHilbertCompactAPI.forwardIntegral (seed T Δ χ j ξ)=
      KLIntegrableForward.raw (fun x : Positive => seed T Δ χ j ξ x) :=
    funext (fun t => (KLIntegrableForward.raw_eq_integral (seed T Δ χ j ξ) t).symm)
  rw [he]
  exact h

include hj hξ in
lemma inversion_ae {T Δ : ℝ} (hΔ : 1≤Δ) (hT : Δ^2≤T) :
    (fun t : Positive => KLHilbertCompactAPI.forwardIntegral (seed T Δ χ j ξ) t)=ᵐ[spectral]
      (fun t => AFEWeightedShortPacket.packet T Δ χ j ξ (t:ℝ)) := by
  have h:=KLIntegrableForward.forward_ae (AFEWeightedShortSynthesis.continuous_seed T Δ hΔ hT χ j hj ξ hξ)
    (integrable_majorant χ j hj ξ hξ hΔ hT) (embedding (AFEWeightedShortPacket.vector T Δ hΔ hT χ j hj ξ hξ)) (embedding_ae T Δ hΔ hT χ j hj ξ hξ)
  rw [forward_embedding] at h
  filter_upwards [h,AFEWeightedShortPacket.vector_ae T Δ hΔ hT χ j hj ξ hξ] with t ht hv
  exact (KLIntegrableForward.raw_eq_integral (seed T Δ χ j ξ) t).symm.trans (ht.symm.trans hv)

include hj hξ in
lemma inversion_pos {T Δ t : ℝ} (hΔ : 1≤Δ) (hT : Δ^2≤T) (ht : 0<t) :
    KLHilbertCompactAPI.forwardIntegral (seed T Δ χ j ξ) t=AFEWeightedShortPacket.packet T Δ χ j ξ t := by
  have h:=Measure.eq_of_ae_eq (inversion_ae χ j hj ξ hξ hΔ hT)
    ((continuous_forward χ j hj ξ hξ hΔ hT).comp continuous_subtype_val)
    ((AFEWeightedShortPacket.continuous T Δ χ j hj hξ).comp continuous_subtype_val)
  exact congrFun h ⟨t,ht⟩

include hj hξ in
lemma inversion_nonneg {T Δ t : ℝ} (hΔ : 1≤Δ) (hT : Δ^2≤T) (ht : 0≤t) :
    KLHilbertCompactAPI.forwardIntegral (seed T Δ χ j ξ) t=AFEWeightedShortPacket.packet T Δ χ j ξ t := by
  have h : EqOn (KLHilbertCompactAPI.forwardIntegral (seed T Δ χ j ξ))
      (fun t : ℝ => AFEWeightedShortPacket.packet T Δ χ j ξ t) (Ioi 0) := fun t ht => inversion_pos χ j hj ξ hξ hΔ hT ht
  exact h.closure (continuous_forward χ j hj ξ hξ hΔ hT) (AFEWeightedShortPacket.continuous T Δ χ j hj hξ)
    (by simpa only [closure_Ioi,mem_Ici] using ht)

include hj hξ in
lemma inversion_real {T Δ : ℝ} (hΔ : 1≤Δ) (hT : Δ^2≤T) (t : ℝ) :
    KLComplexForward.value (seed T Δ χ j ξ) (t:ℂ)=AFEWeightedShortPacket.packet T Δ χ j ξ t := by
  change KLHilbertCompactAPI.forwardIntegral (seed T Δ χ j ξ) t=_
  by_cases ht : 0≤t
  · exact inversion_nonneg χ j hj ξ hξ hΔ hT ht
  · have he : KLHilbertCompactAPI.forwardIntegral (seed T Δ χ j ξ) t=
        KLHilbertCompactAPI.forwardIntegral (seed T Δ χ j ξ) (-t) := by
      simp only [KLHilbertCompactAPI.forwardIntegral,ofReal_neg,mul_neg,BesselK.K_neg_order]
    rw [he,inversion_nonneg χ j hj ξ hξ hΔ hT (by linarith),AFEWeightedShortPacket.even]

include hj hξ in
/-- Actual exceptional-strip inversion follows from the identity theorem and a proved spatial moment. -/
lemma inversion {T Δ : ℝ} (hΔ : 1≤Δ) (hT : Δ^2≤T) {z : ℂ} (hz : |z.im|<1) :
    KLComplexForward.value (seed T Δ χ j ξ) z=AFEWeightedShortPacket.complexPacket T Δ χ j ξ z := by
  apply KLComplexForward.eqOn_of_real (continuous_seed χ j hj ξ hξ hΔ hT)
    (spatial_moment χ j hj ξ hξ hΔ hT) _ ?_ hz
  · intro w hw
    change |w.im|<1 at hw
    exact AFEWeightedShortPacket.analytic_complexPacket hΔ T χ j hj hξ w
      (hw.trans (by norm_num : (1:ℝ)<3/2))
  · intro t
    rw [AFEWeightedShortPacket.complexPacket_real]
    exact inversion_real χ j hj ξ hξ hΔ hT t

include hj hξ in
lemma integrable_forward {T Δ : ℝ} (hΔ : 1≤Δ) (hT : Δ^2≤T) {z : ℂ} (hz : |z.im|<1) :
    IntegrableOn (fun x : ℝ => seed T Δ χ j ξ x*BesselK.K (I*z) x/(x:ℂ)) (Ioi 0) :=
  KLComplexForward.integrable (continuous_seed χ j hj ξ hξ hΔ hT) (spatial_moment χ j hj ξ hξ hΔ hT) hz

end DirichletWeylBound.AFEWeightedShortInversion
