module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortSinhNearCompactProfile
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortSinhNearHChart

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AdmissibleShortSinhNearCompactIdentity
open Complex Real Set MeasureTheory ProductMellin HOctantPoisson
open AdmissibleShortSinhNearCompactProfile AdmissibleShortSinhNearLogKernelIdentity
open SinhNearLogPhaseIdentity

lemma integrable_integrand {q : ℕ} (χ : DirichletCharacter ℂ q) {T Δ Y₁ Y₂ : ℝ}
    (hΔ : 1≤Δ) (hDT : Δ≤T) (hY₁ : 0<Y₁) (hY₂ : 0<Y₂)
    (s X R c L : ℝ) (m : Fin 3→ℝ) (a : BroadUniformLogProfile.Index) (z : Space 4) :
    Integrable (fun v : Integration=>integrand χ T Δ Y₁ Y₂ s X R c L m a (z,v)) := by
  apply ((smooth_integrand χ hΔ hDT hY₁ hY₂ s X R c L m a).continuous.comp
    (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact compact_integrationBox
  intro v hv
  by_contra hn
  exact hv (zero_outside χ T Δ Y₁ Y₂ s X R c L m a (z,v) (fun h=>hn h.2))

/-- Fubini and the exact spatial identity recover the original compensated sinh wave. -/
lemma profile_eq {q : ℕ} (χ : DirichletCharacter ℂ q) {T Δ Y₁ Y₂ X R : ℝ}
    (hΔ : 1≤Δ) (hDT : Δ≤T) (hY₁ : 0<Y₁) (hY₂ : 0<Y₂) (hX : 0<X) (hR : 0<R)
    (s c L : ℝ) (m : Fin 3→ℝ) (a : BroadUniformLogProfile.Index) (z : Space 4) :
    profile χ T Δ Y₁ Y₂ s X R c L m a z=
      SinhNearLowWindow.value a L m z*(Real.exp (z 3):ℂ)*cubic c z*
        ∫w : ℝ,ShortSmallCutoff.cutoff w*
          AdmissibleShortSinhPartition.original χ T Δ Y₁ Y₂ s (X*Real.exp (z 3))
            (frequency m z) ((R/(X*Real.exp (z 3)))*w) := by
  have hi := integrable_integrand χ hΔ hDT hY₁ hY₂ s X R c L m a z
  rw [profile,Measure.volume_eq_prod,integral_prod _ (by simpa only [Measure.volume_eq_prod] using hi)]
  simp only [integrand,integral_const_mul,integral_original χ hΔ hDT hY₁ hY₂ hX hR]
  simp only [←mul_assoc]
  rw [←integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with w
  ring

lemma integrable_fixed {q : ℕ} (χ : DirichletCharacter ℂ q) {T Δ Y₁ Y₂ X R : ℝ}
    (hΔ : 1≤Δ) (hDT : Δ≤T) (hY₁ : 0<Y₁) (hY₂ : 0<Y₂) (hX : 0<X) (hR : 0<R)
    (s : ℝ) (m : Fin 3→ℝ) :
    Integrable (fun w : ℝ=>ShortSmallCutoff.cutoff w*
      AdmissibleShortSinhPartition.original χ T Δ Y₁ Y₂ s X m ((R/X)*w)) :=
  ((AdmissibleShortSinhPartition.integrable_original χ hΔ hDT hY₁ hY₂ s X m).comp_mul_left'
    (div_pos hR hX).ne').bdd_mul ShortSmallCutoff.smooth.continuous.aestronglyMeasurable
      (Filter.Eventually.of_forall (fun w=>ShortSmallCutoff.norm_le_one w))

/-- Both original cosine signs synthesize exactly the original fixed-support nearzero piece. -/
lemma pair_eq {q : ℕ} (χ : DirichletCharacter ℂ q) {T Δ Y₁ Y₂ X R : ℝ}
    (hΔ : 1≤Δ) (hDT : Δ≤T) (hY₁ : 0<Y₁) (hY₂ : 0<Y₂) (hX : 0<X) (hR : 0<R)
    (c L : ℝ) (m : Fin 3→ℝ) (a : BroadUniformLogProfile.Index) (z : Space 4) :
    profile χ T Δ Y₁ Y₂ 1 X R c L m a z+profile χ T Δ Y₁ Y₂ (-1) X R c L m a z=
      SinhNearLowWindow.value a L m z*(Real.exp (z 3):ℂ)*cubic c z*
        ∫w : ℝ,AdmissibleShortSinhNearRadius.fixedIntegrand χ T Δ Y₁ Y₂
          (X*Real.exp (z 3)) R (frequency m z) w := by
  rw [profile_eq χ hΔ hDT hY₁ hY₂ hX hR,profile_eq χ hΔ hDT hY₁ hY₂ hX hR,←mul_add,
    ←integral_add (integrable_fixed χ hΔ hDT hY₁ hY₂ (mul_pos hX (Real.exp_pos _)) hR 1 _)
      (integrable_fixed χ hΔ hDT hY₁ hY₂ (mul_pos hX (Real.exp_pos _)) hR (-1) _)]
  congr 1
  apply integral_congr_ae
  filter_upwards [] with w
  unfold AdmissibleShortSinhNearRadius.fixedIntegrand
  ring

def cubicScale (q : ℕ) (e : Signs) (L : Fin 4→ℝ) : ℝ :=
  AdmissibleShortHProfile.phaseSign true e*L 0*L 1*L 2/((q:ℝ)*L 3)

lemma cubic_point (q : ℕ) (e : Signs) (L : Fin 4→ℝ) (z : Space 4) :
    JointModulusMellin.cubicPhase q (AdmissibleShortHProfile.phaseSign true e) (BroadLogCutoffFamily.point L z)=
      cubic (cubicScale q e L) z := by
  unfold JointModulusMellin.cubicPhase cubic cubicScale BroadLogCutoffFamily.point
  congr 1
  simp only [Real.exp_add,Real.exp_sub,Real.exp_neg]
  push_cast
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
  ring

/-- The actual original low H profile is precisely its two smooth compact logarithmic
profiles, with every physical and arithmetic prefactor accounted for. -/
theorem normalized {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {T Δ R : ℝ}
    (hΔ : 1≤Δ) (hDT : Δ≤T) (hR : 0<R) (L : ℝ) (M : ℕ)
    (v : DyadicTailSummation.Index) (e : Signs) (k : PhysicalProfileDyadic.Index 4) (z : Space 4) :
    AdmissibleShortSinhNearHProfile.low χ T Δ R L M v e k (BroadLogCutoffFamily.point (PhysicalProfileDyadic.scales k) z)=
      AdmissibleShortSinhNearHChart.amplitude χ T Δ R v (PhysicalProfileDyadic.scales k)*
        (profile χ T Δ (DyadicRescale.firstScale q v.2) (DyadicRescale.secondScale q ((v.1+1:ℕ):ℝ) v.2)
          1 (AdmissibleShortHGaussianNormalized.center q v.2 (PhysicalProfileDyadic.scales k)) R
          (cubicScale q e (PhysicalProfileDyadic.scales k)) L
          (AdmissibleShortSinhNearHProfile.normalizedFrequency q v.2 e (AdmissibleShortHGaussianNormalized.base (PhysicalProfileDyadic.scales k)))
          (AdmissibleShortHFullFamily.cutoffs q T M,k) z+
         profile χ T Δ (DyadicRescale.firstScale q v.2) (DyadicRescale.secondScale q ((v.1+1:ℕ):ℝ) v.2)
          (-1) (AdmissibleShortHGaussianNormalized.center q v.2 (PhysicalProfileDyadic.scales k)) R
          (cubicScale q e (PhysicalProfileDyadic.scales k)) L
          (AdmissibleShortSinhNearHProfile.normalizedFrequency q v.2 e (AdmissibleShortHGaussianNormalized.base (PhysicalProfileDyadic.scales k)))
          (AdmissibleShortHFullFamily.cutoffs q T M,k) z) := by
  have hq : (0:ℝ)<q := by exact_mod_cast NeZero.pos q
  have h1 : 0<DyadicRescale.firstScale q v.2 := div_pos (DyadicPoisson.scales_pos _ _) hq
  have h2 : 0<DyadicRescale.secondScale q ((v.1+1:ℕ):ℝ) v.2 := by
    unfold DyadicRescale.secondScale
    have hN1 := DyadicPoisson.scales_pos v.2 1
    have hN2 := DyadicPoisson.scales_pos v.2 2
    positivity
  rw [pair_eq χ hΔ hDT h1 h2 (AdmissibleShortHGaussianNormalized.center_pos q v.2 _ (PhysicalProfileDyadic.scales_pos k)) hR,
    AdmissibleShortSinhNearHChart.normalized χ T Δ L hR M v e k z,cubic_point]
  unfold SinhNearLowWindow.value
  ring
end DirichletWeylBound.AdmissibleShortSinhNearCompactIdentity
