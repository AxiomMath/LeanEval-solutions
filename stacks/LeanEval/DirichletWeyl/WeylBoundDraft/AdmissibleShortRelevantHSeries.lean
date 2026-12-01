module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortRetainedHSelection
public import LeanEval.DirichletWeyl.WeylBoundDraft.BroadPhysicalPacketCount

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AdmissibleShortRelevantHSeries
open Complex Real Set ProductMellin PhysicalProfileDyadic HOctantPoisson

/-- Removing an irrelevant packet removes an identically zero continuous profile,
so this step is valid before every spectral projection. -/
lemma profile_zero {q : ℕ}[NeZero q](χ : DirichletCharacter ℂ q)(T Δ : ℝ)(M K : ℕ)
    (v : DyadicTailSummation.Index)(e : Signs){k : Index 4}(σ : ℝ)(κ : ℝ → ℂ)
    (hk : k∈packets 4 K)(hn : k∉BroadPhysicalPacketCount.relevant (AdmissibleShortHFullFamily.cutoffs q T M) K) :
    AdmissibleShortRetainedHProfile.profile χ T Δ M v e k σ κ=0 := by
  funext x
  simp only [AdmissibleShortRetainedHProfile.profile,
    BroadPhysicalPacketCount.weight_zero_of_notMem hk hn x,Complex.ofReal_zero,mul_zero,zero_mul,Pi.zero_apply]

lemma series_zero {q : ℕ}[NeZero q](χ : DirichletCharacter ℂ q)(T Δ : ℝ)(M K : ℕ)
    (v : DyadicTailSummation.Index)(e : Signs){k : Index 4}(σ : ℝ)(κ : ℝ → ℂ)
    (hk : k∈packets 4 K)(hn : k∉BroadPhysicalPacketCount.relevant (AdmissibleShortHFullFamily.cutoffs q T M) K) :
    AdmissibleShortRetainedHSeries.series χ T Δ M v e k σ κ=0 := by
  unfold AdmissibleShortRetainedHSeries.series
  rw [profile_zero χ T Δ M K v e σ κ hk hn]
  simp only [HSeriesMellin.weightedTerm,Pi.zero_apply,mul_zero,tsum_zero]

/-- Exact restriction of any physical H family, with arbitrary packet-dependent
cutoffs, to the K-independent relevant support box. -/
lemma sum_eq {q : ℕ}[NeZero q](χ : DirichletCharacter ℂ q)(T Δ : ℝ)(M K : ℕ)
    (v : DyadicTailSummation.Index)(e : Signs)(σ : ℝ)(κ : Index 4 → ℝ → ℂ)
    (s : Finset (Index 4))(hs : s⊆packets 4 K) :
    (∑k∈s.filter (fun k => k∈BroadPhysicalPacketCount.relevant (AdmissibleShortHFullFamily.cutoffs q T M) K),
      AdmissibleShortRetainedHSeries.series χ T Δ M v e k σ (κ k))=
      ∑k∈s,AdmissibleShortRetainedHSeries.series χ T Δ M v e k σ (κ k) := by
  classical
  apply Finset.sum_subset (Finset.filter_subset ..)
  intro k hk hn
  have hnot : k∉BroadPhysicalPacketCount.relevant (AdmissibleShortHFullFamily.cutoffs q T M) K := by
    simpa only [Finset.mem_filter,hk,true_and] using hn
  exact series_zero χ T Δ M K v e σ (κ k) (hs hk) hnot

end DirichletWeylBound.AdmissibleShortRelevantHSeries
