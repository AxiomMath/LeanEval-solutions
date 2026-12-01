module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortBroadVTailBound
public import LeanEval.DirichletWeyl.WeylBoundDraft.GaussianStationarySupport

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AdmissibleShortRetainedHCompact
open Complex Real Set MeasureTheory ProductMellin PhysicalProfileDyadic HOctantPoisson
open AdmissibleShortHGaussianNormalized StationaryCompactFrequency
open scoped ContDiff

/-- The actual fixed v cutoff used before selecting stationary packets. -/
def cutoff : ℝ→ℂ := AdmissibleShortPhysicalVTail.cutoff AdmissibleShortBroadVTailBound.radius

lemma smooth : ContDiff ℝ ∞ cutoff := ShortSmallCutoff.smooth.comp (contDiff_id.div_const _)

lemma support : Function.support cutoff⊆Icc (-(1/4:ℝ)) (1/4) := by
  intro v hv
  have h := ShortSmallCutoff.support_subset hv
  change -(2:ℝ)≤v/AdmissibleShortBroadVTailBound.radius ∧ v/AdmissibleShortBroadVTailBound.radius≤2 at h
  norm_num [AdmissibleShortBroadVTailBound.radius] at h
  constructor <;> linarith [h.1,h.2]

lemma compact : HasCompactSupport cutoff := HasCompactSupport.of_support_subset_isCompact isCompact_Icc support

lemma abs_le {v : ℝ}(hv : v∈Function.support cutoff) : |v|≤1/4 := _root_.abs_le.mpr (support hv)

/-- The actual broad normalized log support has the fixed scale box B=2. -/
lemma scaleBox {z : Space 4}(hz : z∈BroadLogCutoffFamily.box) : InScaleBox 2 z := by
  intro i
  have h := hz i.castSucc
  constructor
  · calc
      (1/2:ℝ)=Real.exp (-Real.log 2) := by rw [Real.exp_neg,Real.exp_log (by norm_num)];norm_num
      _ ≤ Real.exp (-z i.castSucc) := Real.exp_le_exp.mpr (by linarith [h.2])
  · calc
      Real.exp (-z i.castSucc)≤Real.exp (Real.log 2) := Real.exp_le_exp.mpr (by linarith [h.1])
      _ = 2 := Real.exp_log (by norm_num)

lemma family_scaleBox (p : BroadUniformLogProfile.Index){z : Space 4}
    (hz : z∈Function.support (BroadUniformLogProfile.family.value p)) : InScaleBox 2 z :=
  scaleBox (BroadLogCutoffFamily.support_slice _ hz)

/-- The one fixed compact parameter set valid for every broad dyadic packet. -/
def parameterSet : Set (Fin 3→ℝ) := scaledBox 2 (1/4)

lemma compact_parameterSet : IsCompact parameterSet := compact_scaledBox _ _

lemma parameters_mem {a : Fin 3→ℝ}(ha : a∈baseBox 2 (1/4)){z : Space 4}
    (hz : z∈BroadLogCutoffFamily.box) : GaussianTransverseChart.scaled a z∈parameterSet :=
  scaled_mem (by norm_num) ha (scaleBox hz)

/-- Inactive base frequencies kill the actual compact-v original carriers, before projection. -/
lemma original_zero {q : ℕ}(χ : DirichletCharacter ℂ q)(p : BroadUniformLogProfile.Index)
    (σ T Δ b u r₁ r₂ x : ℝ){a : Fin 3→ℝ}(ha : a∉baseBox 2 (1/4))(z : Space 4) :
    CarrierTransverseRemainder.original χ 0 0 0 (BroadUniformLogProfile.family.value p) cutoff
      σ T Δ b u r₁ r₂ x a z=0 :=
  GaussianStationarySupport.raw_zero_outside (by norm_num) (by norm_num) ha
    (fun _ hz=>family_scaleBox p hz) (fun _ hv=>abs_le hv) χ 0 0 0 _ _ _ _ _ _ _ _ _ _ z

/-- Inverse of the exact physical log map on the positive orthant. -/
def logPoint (L : Fin 4→ℝ)(x : Space 4) : Space 4 := WithLp.toLp 2 (fun i=>Real.log (L i/x i))

lemma point_logPoint (L : Fin 4→ℝ)(hL : ∀i,0<L i){x : Space 4}(hx : x∈positive) :
    BroadLogCutoffFamily.point L (logPoint L x)=x := by
  ext i
  change L i*Real.exp (-Real.log (L i/x i))=x i
  rw [Real.exp_neg,Real.exp_log (div_pos (hL i) (hx i))]
  field_simp [(hL i).ne']

/-- The full continuous original H profile is zero outside the fixed base parameter box. -/
lemma profile_zero {q : ℕ}[NeZero q](χ : DirichletCharacter ℂ q){T Δ σ : ℝ}
    (hΔ : 1≤Δ)(hDT : Δ≤T)(hσ : σ^2=1)(M : ℕ)(v : DyadicTailSummation.Index)
    (e : Signs)(k : Index 4)
    (ha : stationary σ v.2 e (PhysicalProfileDyadic.scales k)∉baseBox 2 (1/4)) :
    AdmissibleShortRetainedHProfile.profile χ T Δ M v e k σ cutoff=0 := by
  funext x
  by_cases hx : BroadFourCutoff.value (AdmissibleShortHFullFamily.cutoffs q T M) x=0
  · simp [AdmissibleShortRetainedHProfile.profile,hx]
  · have hp : x∈positive := fun i=>lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2)
      (BroadFourCutoff.support _ hx i).1
    rw [←point_logPoint (PhysicalProfileDyadic.scales k) (PhysicalProfileDyadic.scales_pos k) hp,
      AdmissibleShortRetainedHProfile.normalized χ hΔ hDT hσ M v e k smooth compact]
    rw [original_zero χ _ _ _ _ _ _ _ _ _ ha,original_zero χ _ _ _ _ _ _ _ _ _ ha]
    simp

lemma series_zero {q : ℕ}[NeZero q](χ : DirichletCharacter ℂ q){T Δ σ : ℝ}
    (hΔ : 1≤Δ)(hDT : Δ≤T)(hσ : σ^2=1)(M : ℕ)(v : DyadicTailSummation.Index)
    (e : Signs)(k : Index 4)
    (ha : stationary σ v.2 e (PhysicalProfileDyadic.scales k)∉baseBox 2 (1/4)) :
    AdmissibleShortRetainedHSeries.series χ T Δ M v e k σ cutoff=0 := by
  simp only [AdmissibleShortRetainedHSeries.series,profile_zero χ hΔ hDT hσ M v e k ha,
    HSeriesMellin.weightedTerm,Pi.zero_apply,mul_zero,tsum_zero]

end DirichletWeylBound.AdmissibleShortRetainedHCompact
