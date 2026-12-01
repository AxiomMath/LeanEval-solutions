module

public import LeanEval.DirichletWeyl.WeylBoundDraft.PositiveIntervalCutoff
public import LeanEval.DirichletWeyl.WeylBoundDraft.ExponentialPhaseMellin
public import LeanEval.DirichletWeyl.WeylBoundDraft.CompactJetBounds

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Real Set
open scoped ContDiff
namespace DirichletWeylBound.PositiveIntervalCutoffLogJets

/-- A fixed smooth positive interval cutoff has one compact logarithmic support
and a genuine bound for all requested logarithmic jets. -/
lemma exists_data (K : ℝ)(hK : 1≤K)(N : ℕ) :
    ∃u₀ u₁ B : ℝ,u₀<u₁ ∧ 1≤B ∧
      Function.support (PositiveIntervalCutoff.cutoff (1/K) K)⊆Icc (Real.exp u₀) (Real.exp u₁) ∧
      ∀k≤N,∀z∈Icc u₀ u₁,
        ‖iteratedDeriv k (ExponentialPhaseMellin.logAmplitude (PositiveIntervalCutoff.cutoff (1/K) K)) z‖≤B := by
  have hK0 : 0<K := lt_of_lt_of_le zero_lt_one hK
  let η := PositiveIntervalCutoff.cutoff (1/K) K
  let u₀ := Real.log ((1/K)/2)
  let u₁ := Real.log (2*K)
  have hlo : 0<(1/K)/2 := by positivity
  have hhi : 0<2*K := by positivity
  have hlt : (1/K)/2<2*K := by
    have h := (div_le_one hK0).mpr hK
    nlinarith only [h,hK]
  have hu : u₀<u₁ := Real.log_lt_log hlo hlt
  have hη : ContDiff ℝ ∞ η := PositiveIntervalCutoff.contDiff _ _
  have hsupport : Function.support η⊆Icc (Real.exp u₀) (Real.exp u₁) := by
    dsimp only [u₀,u₁]
    rw [Real.exp_log hlo,Real.exp_log hhi]
    exact PositiveIntervalCutoff.support (by positivity) hK0
  obtain ⟨B,hB,hjets⟩ := CompactJetBounds.exists_jet_bound
    (ExponentialPhaseMellin.contDiff_logAmplitude hη) isCompact_Icc N
  refine ⟨u₀,u₁,B,hu,hB,hsupport,?_⟩
  intro k hk z hz
  simpa only [norm_iteratedFDeriv_eq_norm_iteratedDeriv] using hjets k hk z hz

end DirichletWeylBound.PositiveIntervalCutoffLogJets
