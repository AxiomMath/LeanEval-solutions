module

public import LeanEval.DirichletWeyl.WeylBoundDraft.PositiveLogProfileTransport
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortRetainedHCore
public import LeanEval.DirichletWeyl.WeylBoundDraft.CarrierTransverseRawJets

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AdmissibleShortRetainedHSmooth
open Complex Real Set MeasureTheory ProductMellin PhysicalProfileDyadic HOctantPoisson
open scoped ContDiff

/-- The normalized logarithmic function of the literal retained physical H profile. -/
def logProfile {q : ℕ}(χ : DirichletCharacter ℂ q)(T Δ : ℝ)(M : ℕ)(v : DyadicTailSummation.Index)
    (e : Signs)(k : Index 4)(σ : ℝ)(κ : ℝ→ℂ)(z : Space 4) : ℂ :=
  AdmissibleShortRetainedHProfile.amplitude χ T Δ v (PhysicalProfileDyadic.scales k)*
    (AdmissibleShortRetainedHCore.carrier χ T Δ M v e k σ T κ z+
      AdmissibleShortRetainedHCore.carrier χ T Δ M v e k σ (-T) κ z)

lemma smooth_carrier {q : ℕ}(χ : DirichletCharacter ℂ q){T Δ b : ℝ}
    (hΔ : 1≤Δ)(hDT : Δ≤T)(hb : |b|≤T)(M : ℕ)(v : DyadicTailSummation.Index)
    (e : Signs)(k : Index 4)(σ : ℝ){κ : ℝ→ℂ}(hκ : ContDiff ℝ ∞ κ)(hκc : HasCompactSupport κ) :
    ContDiff ℝ ∞ (AdmissibleShortRetainedHCore.carrier χ T Δ M v e k σ b κ) :=
  CarrierTransverseRawJets.contDiff_original χ 0 0 0 (BroadUniformLogProfile.family.smooth _)
    hκ hκc hΔ hDT hb _ _ _ _ _ _

lemma smooth_logProfile {q : ℕ}(χ : DirichletCharacter ℂ q){T Δ : ℝ}
    (hΔ : 1≤Δ)(hDT : Δ≤T)(M : ℕ)(v : DyadicTailSummation.Index)
    (e : Signs)(k : Index 4)(σ : ℝ){κ : ℝ→ℂ}(hκ : ContDiff ℝ ∞ κ)(hκc : HasCompactSupport κ) :
    ContDiff ℝ ∞ (logProfile χ T Δ M v e k σ κ) := by
  have hT : 0≤T := by linarith
  exact contDiff_const.mul ((smooth_carrier χ hΔ hDT (by simp [abs_of_nonneg hT]) M v e k σ hκ hκc).add
    (smooth_carrier χ hΔ hDT (by simp [abs_of_nonneg hT]) M v e k σ hκ hκc))

/-- True compact positive support of the NEW stationary-retained H profile. -/
lemma support {q : ℕ}(χ : DirichletCharacter ℂ q)(T Δ : ℝ)(M : ℕ)(v : DyadicTailSummation.Index)
    (e : Signs)(k : Index 4)(σ : ℝ)(κ : ℝ→ℂ) :
    Function.support (AdmissibleShortRetainedHProfile.profile χ T Δ M v e k σ κ)⊆
      box (fun _=>1/2) (fun i=>2*((AdmissibleShortHFullFamily.cutoffs q T M i:ℝ)+1)) := by
  intro x hx
  apply BroadFourCutoff.support _
  intro hz
  exact hx (by simp [AdmissibleShortRetainedHProfile.profile,hz])

lemma compact {q : ℕ}(χ : DirichletCharacter ℂ q)(T Δ : ℝ)(M : ℕ)(v : DyadicTailSummation.Index)
    (e : Signs)(k : Index 4)(σ : ℝ)(κ : ℝ→ℂ) :
    HasCompactSupport (AdmissibleShortRetainedHProfile.profile χ T Δ M v e k σ κ) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_box _ _) (support χ T Δ M v e k σ κ)

/-- Global smoothness of the literal retained H profile via its actual normalized identity. -/
lemma smooth {q : ℕ}[NeZero q](χ : DirichletCharacter ℂ q){T Δ σ : ℝ}
    (hΔ : 1≤Δ)(hDT : Δ≤T)(hσ : σ^2=1)(M : ℕ)(v : DyadicTailSummation.Index)
    (e : Signs)(k : Index 4){κ : ℝ→ℂ}(hκ : ContDiff ℝ ∞ κ)(hκc : HasCompactSupport κ) :
    ContDiff ℝ ∞ (AdmissibleShortRetainedHProfile.profile χ T Δ M v e k σ κ) :=
  PositiveLogProfileTransport.smooth (PhysicalProfileDyadic.scales k) (PhysicalProfileDyadic.scales_pos k)
    (smooth_logProfile χ hΔ hDT M v e k σ hκ hκc)
    (AdmissibleShortRetainedHCore.normalized χ hΔ hDT hσ M v e k hκ hκc)
    (fun _=>by norm_num) (support χ T Δ M v e k σ κ)

/-- Exact physical Mellin transform, retaining every coordinate scale and original amplitude. -/
lemma mellin_eq {q : ℕ}[NeZero q](χ : DirichletCharacter ℂ q){T Δ σ : ℝ}
    (hΔ : 1≤Δ)(hDT : Δ≤T)(hσ : σ^2=1)(M : ℕ)(v : DyadicTailSummation.Index)
    (e : Signs)(k : Index 4){κ : ℝ→ℂ}(hκ : ContDiff ℝ ∞ κ)(hκc : HasCompactSupport κ)(s : Fin 4→ℂ) :
    mellin (AdmissibleShortRetainedHProfile.profile χ T Δ M v e k σ κ) s=
      MellinScaling.factor (PhysicalProfileDyadic.scales k) s*
        CompactLogMellin.transform (logProfile χ T Δ M v e k σ κ) s :=
  PositiveLogProfileTransport.mellin_eq (PhysicalProfileDyadic.scales k) (PhysicalProfileDyadic.scales_pos k) _ _
    (AdmissibleShortRetainedHCore.normalized χ hΔ hDT hσ M v e k hκ hκc) s

end DirichletWeylBound.AdmissibleShortRetainedHSmooth
