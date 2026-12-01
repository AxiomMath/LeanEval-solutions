module

public import LeanEval.DirichletWeyl.WeylBoundDraft.ShortExponentialMultiplier
public import LeanEval.DirichletWeyl.WeylBoundDraft.CompactJetBounds

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set
open scoped ContDiff
namespace DirichletWeylBound.FixedExponentialMultiplier
open ExponentialPhaseMellin ShortExponentialMultiplier

lemma exists_log_jets {η : ℝ → ℂ} (hη : ContDiff ℝ ∞ η) (u₀ u₁ : ℝ) (N : ℕ) :
    ∃B : ℝ,0<B ∧ ∀j≤N,∀u∈Icc u₀ u₁,‖iteratedDeriv j (logAmplitude η) u‖≤B := by
  obtain ⟨B,hB,hb⟩ := CompactJetBounds.exists_jet_bound (contDiff_logAmplitude hη)
    (isCompact_Icc : IsCompact (Icc u₀ u₁)) N
  refine ⟨B,lt_of_lt_of_le zero_lt_one hB,?_⟩
  intro j hj u hu
  simpa only [norm_iteratedFDeriv_eq_norm_iteratedDeriv] using hb j hj u hu

/-- A fixed genuine smooth cutoff has a scalar Mellin envelope with no derivative premise. -/
theorem exists_envelope {η : ℝ → ℂ} (hη : ContDiff ℝ ∞ η) {u₀ u₁ : ℝ} (hu : u₀<u₁)
    (hs : Function.support η ⊆ Icc (Real.exp u₀) (Real.exp u₁)) :
    ∃C : ℝ,0<C ∧ ∀P y : ℝ,
      ‖kernel η P y‖≤(C/Real.sqrt (1+|y|))/(1+|y|/(1+|P|))^4 := by
  obtain ⟨C,hC,hb⟩ := ShortExponentialMultiplier.exists_envelope hu
  obtain ⟨B,hB,hjet⟩ := exists_log_jets hη u₀ u₁ 5
  exact ⟨C*B,mul_pos hC hB,fun P y => hb η hη hs P y B hB.le hjet⟩

/-- The same fixed cutoff has arbitrary genuine lower spectral tails. -/
theorem exists_lower_tail {η : ℝ → ℂ} (hη : ContDiff ℝ ∞ η) {u₀ u₁ : ℝ} (hu : u₀<u₁)
    (hs : Function.support η ⊆ Icc (Real.exp u₀) (Real.exp u₁)) (N : ℕ) :
    ∃C : ℝ,0<C ∧ ∀P y : ℝ,1≤|P| → |y|≤Real.exp u₀*|P|/2 →
      ‖kernel η P y‖≤C*(1+|P|+|y|)^(-(N:ℝ)) := by
  obtain ⟨C,hC,hb⟩ := ShortExponentialMultiplier.exists_lower_tail N hu
  obtain ⟨B,hB,hjet⟩ := exists_log_jets hη u₀ u₁ N
  exact ⟨C*B,mul_pos hC hB,fun P y hP hy => hb η hη hs P y B hP hB.le hjet hy⟩

end DirichletWeylBound.FixedExponentialMultiplier
