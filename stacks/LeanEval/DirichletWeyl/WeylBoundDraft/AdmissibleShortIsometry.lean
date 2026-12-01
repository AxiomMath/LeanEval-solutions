module

public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalKLAdmissibleShort

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AdmissibleShortIsometry
open Complex Set MeasureTheory PositiveWeightedL2Core KLHilbertMeasures KLHilbertIsometry
open AdmissibleShortSynthesis

lemma norm_identity {T Δ : ℝ} (hΔ : 1≤Δ) (hT : Δ^2≤T) :
    (∫x : Positive,‖seed T Δ x‖^2 ∂spatial)=
      ∫t : Positive,‖AdmissibleShortRoot.root T Δ (t:ℝ)‖^2 ∂spectral := by
  calc
    _ = ∫x : Positive,‖embedding (AdmissibleShortL2.vector T Δ hΔ hT) x‖^2 ∂spatial := by
      apply integral_congr_ae
      filter_upwards [embedding_ae hΔ hT] with x hx
      rw [hx]
    _ = ‖embedding (AdmissibleShortL2.vector T Δ hΔ hT)‖^2 := (KLCompactLinear.norm_sq_integral _).symm
    _ = ‖AdmissibleShortL2.vector T Δ hΔ hT‖^2 := by rw [embedding.norm_map]
    _ = ∫t : Positive,‖AdmissibleShortL2.vector T Δ hΔ hT t‖^2 ∂spectral := KLCompactLinear.norm_sq_integral _
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [AdmissibleShortL2.vector_ae T Δ hΔ hT] with t ht
      rw [ht]

lemma isometry {T Δ : ℝ} (hΔ : 1≤Δ) (hT : Δ^2≤T) :
    IntegrableOn (fun x : ℝ => ‖seed T Δ x‖^2/x) (Ioi 0) ∧
      (∫x : ℝ in Ioi 0,‖seed T Δ x‖^2/x)=
        (2/Real.pi^2)*(∫t : ℝ in Ioi 0,‖AdmissibleShortRoot.root T Δ (t:ℂ)‖^2*t*Real.sinh (Real.pi*t)) := by
  have hm:=memLp_seed hΔ hT
  have hi:=(memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm
  rw [integrable_spatial (fun x : ℝ => ‖seed T Δ x‖^2)] at hi
  have he:=norm_identity hΔ hT
  rw [integral_spatial (fun x : ℝ => ‖seed T Δ x‖^2),
    integral_spectral (fun t : ℝ => ‖AdmissibleShortRoot.root T Δ (t:ℂ)‖^2)] at he
  have hs : (∫t : ℝ in Ioi 0,spectralWeight t • ‖AdmissibleShortRoot.root T Δ (t:ℂ)‖^2)=
      (2/Real.pi^2)*(∫t : ℝ in Ioi 0,‖AdmissibleShortRoot.root T Δ (t:ℂ)‖^2*t*Real.sinh (Real.pi*t)) := by
    rw [←integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    simp only [spectralWeight,smul_eq_mul]
    ring
  rw [hs] at he
  exact ⟨by simpa only [spatialWeight,smul_eq_mul,one_div,div_eq_mul_inv,mul_comm,mul_one,one_mul] using hi,
    by simpa only [spatialWeight,smul_eq_mul,one_div,div_eq_mul_inv,mul_comm,mul_one,one_mul] using he⟩

lemma original_isometry {T Δ : ℝ} (hΔ : 1≤Δ) (hT : Δ^2≤T) :
    IntegrableOn (fun y : ℝ => ‖OriginalKLAdmissibleShort.seed T Δ y‖^2/y^2) (Ioi 0) ∧
      (∫y : ℝ in Ioi 0,‖OriginalKLAdmissibleShort.seed T Δ y‖^2/y^2)=
        (2/Real.pi^2)*(∫t : ℝ in Ioi 0,‖AdmissibleShortRoot.root T Δ (t:ℂ)‖^2*t*Real.sinh (Real.pi*t)) := by
  obtain ⟨hi,he⟩:=isometry hΔ hT
  have hc : 0<2*Real.pi := by positivity
  exact ⟨PoincareKLSeed.integrable_energy hc _ hi,(PoincareKLSeed.energy_eq hc _).trans he⟩

end DirichletWeylBound.AdmissibleShortIsometry
