module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortSpatialUniformJets

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AdmissibleShortSpatialAmplitude
open Complex MeasureTheory Set Filter CoupledPoissonWeight
open AdmissibleShortSpatialUniformJets
open scoped ContDiff Topology

lemma smooth {q : ℕ}(χ : DirichletCharacter ℂ q){T Δ Y₁ Y₂ : ℝ}
    (hΔ : 1≤Δ)(hDT : Δ≤T)(hY₁ : 0<Y₁)(hY₂ : 0<Y₂)(v : ℝ) :
    ContDiff ℝ ∞ (amplitude χ T Δ Y₁ Y₂ v) := by
  rw [←unit_eq_amplitude]
  exact (RescaledMinusJets.hasFTaylorSeries_integral_of_dominated_jets _
    (fun t => contDiff_integrand χ T Δ v t hY₁ hY₂)
    (dominated_integrand χ hΔ hDT hY₁ hY₂ v).1 (dominated_integrand χ hΔ hDT hY₁ hY₂ v).2).contDiff

lemma continuous_joint {q : ℕ}(χ : DirichletCharacter ℂ q){T Δ Y₁ Y₂ : ℝ}
    (hΔ : 1≤Δ)(hDT : Δ≤T)(hY₁ : 0<Y₁)(hY₂ : 0<Y₂) :
    Continuous (fun p : Space×ℝ => amplitude χ T Δ Y₁ Y₂ p.2 p.1) := by
  simp_rw [←unit_eq_amplitude]
  obtain ⟨C,hC,hb⟩ := exists_integrand_bound 0
  obtain ⟨M,hM,hm⟩ := exists_base_mass
  unfold unit
  apply continuous_of_dominated (bound:=fun t => C*‖base T Δ 0 t‖)
  · intro p
    exact (measurable_integrand χ T Δ p.2 hY₁ hY₂ p.1).aestronglyMeasurable
  · intro p
    filter_upwards [] with t
    have h := hb χ T Δ p.2 t Y₁ Y₂ hY₁ hY₂ 0 le_rfl p.1
    rw [norm_iteratedFDeriv_zero] at h
    apply h.trans
    apply mul_le_mul_of_nonneg_left _ hC.le
    simpa only [base,mul_zero,Real.cos_zero,Complex.ofReal_one,mul_one] using norm_base_le T Δ p.2 t
  · exact (hm T Δ 0 hΔ hDT).1.const_mul C
  · filter_upwards [] with t
    unfold integrand base
    apply Continuous.mul
    · fun_prop
    · exact (contDiff_multiplier.continuous.comp continuous_fst).mul
        ((CoshSpatialUnit.contDiff_weightPair χ t hY₁ hY₂).continuous.comp continuous_fst)

end DirichletWeylBound.AdmissibleShortSpatialAmplitude
