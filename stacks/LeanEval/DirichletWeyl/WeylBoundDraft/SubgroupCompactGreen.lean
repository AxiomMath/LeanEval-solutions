module

public import LeanEval.DirichletWeyl.WeylBoundDraft.SubgroupCompactPoincare

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.SubgroupCompactPoincare
open HyperbolicQuotient CompactPoincareSeries CompactEuclideanGreen CompactPoincareLaplacian
open MobiusLaplacian CompactQuotientGreen Complex MeasureTheory Filter
open scoped Topology ContDiff ComplexConjugate

lemma hypLap_term (H : Subgroup EffectiveModular) {φ : ℂ → ℂ} (hφ : ContDiff ℝ ∞ φ)
    (g : H) {z : ℂ} (hz : z ∈ upper) :
    hypLap (fun w => term H φ g (UpperHalfPlane.ofComplex w)) z =
      term H (hypLap φ) g (UpperHalfPlane.ofComplex z) := by
  let a := lift g
  have he : (fun w => term H φ g (UpperHalfPlane.ofComplex w)) =ᶠ[𝓝 z]
      φ ∘ PoincareSeries.mobius a := by
    filter_upwards [upper_open.mem_nhds hz] with w hw
    change φ (g • UpperHalfPlane.ofComplex w : UpperHalfPlane) = φ (PoincareSeries.mobius a w)
    rw [lift_smul,UpperHalfPlane.ofComplex_apply_of_im_pos hw]
    congr 1
    simpa [PoincareSeries.mobius] using UpperHalfPlane.coe_specialLinearGroup_apply a ⟨w,hw⟩
  rw [hypLap_congr he,hypLap_mobius a hz (hφ.of_le (by simp)).contDiffAt]
  change hypLap φ (PoincareSeries.mobius a z) = hypLap φ (g • UpperHalfPlane.ofComplex z : UpperHalfPlane)
  rw [lift_smul,UpperHalfPlane.ofComplex_apply_of_im_pos hz,coe_mobius a ⟨z,hz⟩]

theorem hypLap_chart (H : Subgroup EffectiveModular) {φ : ℂ → ℂ} (hs : SeedSupport φ)
    (hφ : ContDiff ℝ ∞ φ) {z : ℂ} (hz : z ∈ upper) :
    hypLap (chart H φ) z = chart H (hypLap φ) z := by
  obtain ⟨s, hloc⟩ := chart_finite_locally H hs hz
  have he := LocallyFiniteDerivatives.tsum_eventually_eq_sum hloc
  rw [show chart H φ = (fun w => ∑' g, term H φ g (UpperHalfPlane.ofComplex w)) from rfl,
    hypLap_congr he, hypLap_sum s _ (fun g _ => contDiffAt_term H (hφ.of_le (by simp)) g hz)]
  change (∑ g ∈ s, hypLap (fun w => term H φ g (UpperHalfPlane.ofComplex w)) z) =
    ∑' g, term H (hypLap φ) g (UpperHalfPlane.ofComplex z)
  simp_rw [hypLap_term H hφ _ hz]
  symm
  apply tsum_eq_sum
  intro g hg
  rw [← hypLap_term H hφ g hz]
  have he0 : (fun w => term H φ g (UpperHalfPlane.ofComplex w)) =ᶠ[𝓝 z] fun _ => 0 :=
    hloc.mono (fun _ hw => hw g hg)
  rw [hypLap_congr he0, hypLap_zero]

theorem periodization_integrable (H : Subgroup EffectiveModular) {f : UpperHalfPlane → ℂ} (hf : Integrable f) :
    IntegrableOn (fun z => ∑' g : H, f (g • z)) (subgroupDomain H) := by
  have hi (g : H) : IntegrableOn (fun z => f (g • z)) (subgroupDomain H) :=
    ((measurePreserving_smul g volume).integrable_comp_of_integrable hf).integrableOn
  refine ⟨AEStronglyMeasurable.tsum (fun g => (hi g).aestronglyMeasurable), ?_⟩
  apply lt_of_le_of_lt (lintegral_mono (fun z => enorm_tsum_le_tsum_enorm))
  rw [lintegral_tsum (fun g => (hi g).aestronglyMeasurable.enorm),
    ← (subgroupDomain_fundamental H).lintegral_eq_tsum'' (fun z => ‖f z‖ₑ)]
  exact hf.hasFiniteIntegral

/-- Exact full-group unfolding, justified by absolute sum-integral convergence. -/
theorem integral_periodization (H : Subgroup EffectiveModular) {f : UpperHalfPlane → ℂ} (hf : Integrable f) :
    (∫ z in subgroupDomain H, ∑' g : H, f (g • z)) = ∫ z, f z := by
  rw [integral_tsum]
  · exact ((subgroupDomain_fundamental H).integral_eq_tsum'' f hf).symm
  · intro g
    exact ((measurePreserving_smul g volume).integrable_comp_of_integrable hf).integrableOn.aestronglyMeasurable
  · rw [← (subgroupDomain_fundamental H).lintegral_eq_tsum'' (fun z => ‖f z‖ₑ)]
    exact hf.hasFiniteIntegral.ne

theorem compact_unfold (H : Subgroup EffectiveModular) {φ : ℂ → ℂ} (hs : SeedSupport φ) (hφ : Continuous φ)
    {F : UpperHalfPlane → ℂ} (hFc : Continuous F)
    (hF : ∀ g : H, ∀ z, F (g • z) = F z) :
    IntegrableOn (fun z => series H φ z * conj (F z)) (subgroupDomain H) ∧
    (∫ z in subgroupDomain H, series H φ z * conj (F z)) =
      ∫ z : UpperHalfPlane, φ z * conj (F z) := by
  have hi := CompactPoincareUnfolding.integrable_seed_pair hs hφ hFc
  have he : (fun z => series H φ z * conj (F z)) =
      (fun z => ∑' g : H, φ (g • z : UpperHalfPlane) * conj (F (g • z))) := by
    funext z
    simp_rw [hF]
    exact (tsum_mul_right).symm
  rw [he]
  exact ⟨periodization_integrable H hi, integral_periodization H hi⟩

theorem Delta_automorphic (H : Subgroup EffectiveModular) {F : UpperHalfPlane → ℂ}
    (hF : ContDiffOn ℝ 2 (coord F) upper)
    (hA : ∀ g : H, ∀ z, F (g • z) = F z) :
    ∀ g : H, ∀ z, Delta F (g • z) = Delta F z := by
  intro g z
  let a := lift g
  have he : coord F ∘ PoincareSeries.mobius a =ᶠ[𝓝 (z : ℂ)] coord F := by
    filter_upwards [upper_open.mem_nhds z.im_pos] with w hw
    change F (UpperHalfPlane.ofComplex (PoincareSeries.mobius a w)) = F (UpperHalfPlane.ofComplex w)
    have hh : UpperHalfPlane.ofComplex (PoincareSeries.mobius a w) =
        a • UpperHalfPlane.ofComplex w := by
      rw [UpperHalfPlane.ofComplex_apply_of_im_pos hw]
      exact (PoincareSeries.coe_smul_eq_mobius a ⟨w,hw⟩).symm
    rw [hh,←lift_smul g]
    exact hA g _
  have hp : PoincareSeries.mobius a z ∈ upper := by
    rw [coe_mobius]
    exact (a • z).im_pos
  have hl := hypLap_mobius a z.im_pos (hF.contDiffAt (upper_open.mem_nhds hp))
  rw [coe_mobius] at hl
  rw [lift_smul]
  exact hl.symm.trans (hypLap_congr he)

theorem Delta_series (H : Subgroup EffectiveModular) {φ : ℂ → ℂ} (hs : SeedSupport φ) (hφ : ContDiff ℝ ∞ φ)
    (z : UpperHalfPlane) : Delta (series H φ) z = series H (hypLap φ) z := by
  have h := hypLap_chart H hs hφ z.im_pos
  simpa only [Delta, coord, chart, UpperHalfPlane.ofComplex_apply] using! h

/-- Quotient weak Green on compact Poincaré tests against any actual C² automorphic function. -/
theorem weak_green (H : Subgroup EffectiveModular) {φ : ℂ → ℂ} (hs : SeedSupport φ) (hφ : ContDiff ℝ ∞ φ)
    {F : UpperHalfPlane → ℂ} (hF : ContDiffOn ℝ 2 (coord F) upper)
    (hA : ∀ g : H, ∀ z, F (g • z) = F z) :
    IntegrableOn (fun z => Delta (series H φ) z * conj (F z)) (subgroupDomain H) ∧
    IntegrableOn (fun z => series H φ z * conj (Delta F z)) (subgroupDomain H) ∧
    (∫ z in subgroupDomain H, Delta (series H φ) z * conj (F z)) =
      ∫ z in subgroupDomain H, series H φ z * conj (Delta F z) := by
  have hL := compact_unfold H (support_hypLap hs) (smooth_hypLap hφ).continuous
    (continuous_of_coord hF.continuousOn) hA
  have hR := compact_unfold H hs hφ.continuous (continuous_Delta hF) (Delta_automorphic H hF hA)
  simp_rw [Delta_series H hs hφ]
  refine ⟨hL.1, hR.1, ?_⟩
  rw [hL.2, hR.2]
  have hG := (CompactHyperbolicGreen.green hs hφ hF).2.2
  simpa only [coord_coe, Delta] using hG

end DirichletWeylBound.SubgroupCompactPoincare
