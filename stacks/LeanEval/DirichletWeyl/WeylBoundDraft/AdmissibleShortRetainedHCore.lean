module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortRetainedHCompact
public import LeanEval.DirichletWeyl.WeylBoundDraft.CarrierCompactLinearity

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AdmissibleShortRetainedHCore
open Complex Real Set MeasureTheory ProductMellin PhysicalProfileDyadic HOctantPoisson
open AdmissibleShortHGaussianNormalized AdmissibleShortRetainedHCompact
open scoped ContDiff

/-- The intended physical annular core retains the fixed outer v cutoff. -/
def core (d D R v : ℝ) : ℂ := cutoff v*CarrierCorePartition.core d D (v/R)

/-- The genuine compact-v complement of that physical core. -/
def remainder (d D R v : ℝ) : ℂ := cutoff v*(1-CarrierCorePartition.core d D (v/R))

lemma smooth_core (d D R : ℝ) : ContDiff ℝ ∞ (core d D R) :=
  smooth.mul ((CarrierCorePartition.smooth_core d D).comp (contDiff_id.div_const R))

lemma smooth_remainder (d D R : ℝ) : ContDiff ℝ ∞ (remainder d D R) :=
  smooth.mul (contDiff_const.sub ((CarrierCorePartition.smooth_core d D).comp (contDiff_id.div_const R)))

lemma compact_core (d D R : ℝ) : HasCompactSupport (core d D R) := compact.mul_right
lemma compact_remainder (d D R : ℝ) : HasCompactSupport (remainder d D R) := compact.mul_right

/-- The exact same normalized original carrier, with actual arithmetic/spatial parameters. -/
def carrier {q : ℕ}(χ : DirichletCharacter ℂ q)(T Δ : ℝ)(M : ℕ)(v : DyadicTailSummation.Index)
    (e : Signs)(k : Index 4)(σ b : ℝ)(κ : ℝ→ℂ) : Space 4→ℂ :=
  CarrierTransverseRemainder.original χ 0 0 0
    (BroadUniformLogProfile.family.value (AdmissibleShortHFullFamily.cutoffs q T M,k)) κ σ T Δ b
    (Real.log (AdmissibleShortHGaussianNormalized.center q v.2 (PhysicalProfileDyadic.scales k)))
    (Real.log (DyadicRescale.firstScale q v.2))
    (Real.log (DyadicRescale.secondScale q ((v.1+1:ℕ):ℝ) v.2))
    (AdmissibleShortRetainedHProfile.phaseScale q v e k σ)
    (stationary σ v.2 e (PhysicalProfileDyadic.scales k))

lemma normalized {q : ℕ}[NeZero q](χ : DirichletCharacter ℂ q){T Δ σ : ℝ}
    (hΔ : 1≤Δ)(hDT : Δ≤T)(hσ : σ^2=1)(M : ℕ)(v : DyadicTailSummation.Index)
    (e : Signs)(k : Index 4){κ : ℝ→ℂ}(hκ : ContDiff ℝ ∞ κ)(hκc : HasCompactSupport κ)(z : Space 4) :
    AdmissibleShortRetainedHProfile.profile χ T Δ M v e k σ κ
      (BroadLogCutoffFamily.point (PhysicalProfileDyadic.scales k) z)=
      AdmissibleShortRetainedHProfile.amplitude χ T Δ v (PhysicalProfileDyadic.scales k)*
        (carrier χ T Δ M v e k σ T κ z+carrier χ T Δ M v e k σ (-T) κ z) :=
  AdmissibleShortRetainedHProfile.normalized χ hΔ hDT hσ M v e k hκ hκc z

lemma carrier_split {q : ℕ}(χ : DirichletCharacter ℂ q){T Δ b : ℝ}
    (hΔ : 1≤Δ)(hDT : Δ≤T)(hb : |b|≤T)(M : ℕ)(v : DyadicTailSummation.Index)
    (e : Signs)(k : Index 4)(σ d D R : ℝ)(z : Space 4) :
    carrier χ T Δ M v e k σ b cutoff z=
      carrier χ T Δ M v e k σ b (core d D R) z+
      carrier χ T Δ M v e k σ b (remainder d D R) z := by
  have he : cutoff=(fun w=>core d D R w+remainder d D R w) := by funext w;unfold core remainder;ring
  have h := congrFun (CarrierCompactLinearity.original_add χ 0 0 0
    (BroadUniformLogProfile.family.value (AdmissibleShortHFullFamily.cutoffs q T M,k))
    (smooth_core d D R) (smooth_remainder d D R) (compact_core d D R) (compact_remainder d D R)
    σ hΔ hDT hb
    (Real.log (AdmissibleShortHGaussianNormalized.center q v.2 (PhysicalProfileDyadic.scales k)))
    (Real.log (DyadicRescale.firstScale q v.2))
    (Real.log (DyadicRescale.secondScale q ((v.1+1:ℕ):ℝ) v.2))
    (AdmissibleShortRetainedHProfile.phaseScale q v e k σ)
    (stationary σ v.2 e (PhysicalProfileDyadic.scales k))) z
  rw [←he] at h
  exact h

/-- Both original ±T carriers split with the same physical annulus and exact prefactor. -/
lemma normalized_split {q : ℕ}[NeZero q](χ : DirichletCharacter ℂ q){T Δ σ : ℝ}
    (hΔ : 1≤Δ)(hDT : Δ≤T)(hσ : σ^2=1)(M : ℕ)(v : DyadicTailSummation.Index)
    (e : Signs)(k : Index 4)(d D R : ℝ)(z : Space 4) :
    AdmissibleShortRetainedHProfile.profile χ T Δ M v e k σ cutoff
      (BroadLogCutoffFamily.point (PhysicalProfileDyadic.scales k) z)=
      AdmissibleShortRetainedHProfile.amplitude χ T Δ v (PhysicalProfileDyadic.scales k)*
        (carrier χ T Δ M v e k σ T (core d D R) z+carrier χ T Δ M v e k σ (-T) (core d D R) z)+
      AdmissibleShortRetainedHProfile.amplitude χ T Δ v (PhysicalProfileDyadic.scales k)*
        (carrier χ T Δ M v e k σ T (remainder d D R) z+carrier χ T Δ M v e k σ (-T) (remainder d D R) z) := by
  have hT : 0≤T := by linarith
  rw [normalized χ hΔ hDT hσ M v e k smooth compact,
    carrier_split χ hΔ hDT (by simp [abs_of_nonneg hT]) M v e k σ d D R,
    carrier_split χ hΔ hDT (by simp [abs_of_nonneg hT]) M v e k σ d D R]
  ring

/-- The actual continuous original compact-v profile splits before Mellin projection. -/
lemma profile_split {q : ℕ}[NeZero q](χ : DirichletCharacter ℂ q){T Δ σ : ℝ}
    (hΔ : 1≤Δ)(hDT : Δ≤T)(hσ : σ^2=1)(M : ℕ)(v : DyadicTailSummation.Index)
    (e : Signs)(k : Index 4)(d D R : ℝ) :
    AdmissibleShortRetainedHProfile.profile χ T Δ M v e k σ cutoff=
      fun x=>AdmissibleShortRetainedHProfile.profile χ T Δ M v e k σ (core d D R) x+
        AdmissibleShortRetainedHProfile.profile χ T Δ M v e k σ (remainder d D R) x := by
  funext x
  by_cases hx : BroadFourCutoff.value (AdmissibleShortHFullFamily.cutoffs q T M) x=0
  · simp [AdmissibleShortRetainedHProfile.profile,hx]
  · have hp : x∈positive := fun i=>lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2)
      (BroadFourCutoff.support _ hx i).1
    rw [←point_logPoint (PhysicalProfileDyadic.scales k) (PhysicalProfileDyadic.scales_pos k) hp,
      normalized_split χ hΔ hDT hσ M v e k d D R,
      normalized χ hΔ hDT hσ M v e k (smooth_core d D R) (compact_core d D R),
      normalized χ hΔ hDT hσ M v e k (smooth_remainder d D R) (compact_remainder d D R)]

/-- Exact sampled H-series core/remainder decomposition with every original coefficient retained. -/
lemma series_split {q : ℕ}[NeZero q](χ : DirichletCharacter ℂ q){T Δ σ : ℝ}
    (hΔ : 1≤Δ)(hDT : Δ≤T)(hσ : σ^2=1)(M : ℕ)(v : DyadicTailSummation.Index)
    (e : Signs)(k : Index 4)(d D R : ℝ) :
    AdmissibleShortRetainedHSeries.series χ T Δ M v e k σ cutoff=
      AdmissibleShortRetainedHSeries.series χ T Δ M v e k σ (core d D R)+
      AdmissibleShortRetainedHSeries.series χ T Δ M v e k σ (remainder d D R) := by
  unfold AdmissibleShortRetainedHSeries.series
  rw [profile_split χ hΔ hDT hσ M v e k d D R]
  simp only [HSeriesMellin.weightedTerm,mul_add]
  exact (AdmissibleShortRetainedHSeries.summable χ T Δ M v e k σ (core d D R)).tsum_add
    (AdmissibleShortRetainedHSeries.summable χ T Δ M v e k σ (remainder d D R))

end DirichletWeylBound.AdmissibleShortRetainedHCore
