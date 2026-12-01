module

public import LeanEval.DirichletWeyl.WeylBoundDraft.FixedExponentialMultiplier

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory
open scoped ContDiff ComplexConjugate
namespace DirichletWeylBound.FixedExponentialUpperTail
open ExponentialPhaseBound ExponentialPhaseSigned ExponentialPhaseMellin

lemma outer_alternative {P t u₀ u₁ : ℝ} (hP : 0≤P)
    (ht : 2*P*Real.exp u₁≤|t|) : t≤P*Real.exp u₀/2 ∨ 2*P*Real.exp u₁≤t := by
  by_cases h : 0≤t
  · exact Or.inr (by simpa only [abs_of_nonneg h] using ht)
  · exact Or.inl (le_trans (le_of_not_ge h) (by positivity))

/-- Genuine arbitrary upper spectral decay for either sign of the phase coefficient. -/
theorem signed (N : ℕ) {u₀ u₁ : ℝ} (hu : u₀<u₁) :
    ∃C : ℝ,0<C ∧ ∀a : ℝ → ℂ,ContDiff ℝ ∞ a → Function.support a ⊆ Icc u₀ u₁ →
      ∀P t B : ℝ,1≤|P| → 0≤B →
      (∀j≤N,∀u∈Icc u₀ u₁,‖iteratedDeriv j a u‖≤B) → 2*|P| *Real.exp u₁≤|t| →
      ‖F P t a‖≤C*B*(1+|P|+|t|)^(-(N:ℝ)) := by
  obtain ⟨C,hC,hb⟩ := ExponentialPhaseTail.exists_tail_bound N hu
  refine ⟨C,hC,?_⟩
  intro a ha hs P t B hP hB hab ht
  by_cases hp : 0≤P
  · rw [abs_of_nonneg hp] at hP ht ⊢
    exact hb a ha hs P t B hP hB hab (outer_alternative hp ht)
  · have ha' : ContDiff ℝ ∞ (fun u => conj (a u)) := Complex.conjCLE.contDiff.comp ha
    have hs' : Function.support (fun u => conj (a u)) ⊆ Icc u₀ u₁ := by
      intro u hu';exact hs (by simpa using hu')
    rw [abs_of_neg (lt_of_not_ge hp)] at hP ht ⊢
    have h := hb _ ha' hs' (-P) (-t) B hP hB (by
      intro j hj u hu'
      rw [iteratedDeriv_conj j ha,Complex.norm_conj]
      exact hab j hj u hu') (outer_alternative (by linarith) (by simpa only [abs_neg] using ht))
    simpa only [F_conj,Complex.norm_conj,abs_neg] using h

/-- Actual fixed scalar Mellin cutoff: all derivative constants are constructed. -/
theorem exists_bound {η : ℝ → ℂ} (hη : ContDiff ℝ ∞ η) {u₀ u₁ : ℝ} (hu : u₀<u₁)
    (hs : Function.support η ⊆ Icc (Real.exp u₀) (Real.exp u₁)) (N : ℕ) :
    ∃C : ℝ,0<C ∧ ∀P y : ℝ,1≤|P| → 2*|P| *Real.exp u₁≤|y| →
      ‖ShortExponentialMultiplier.kernel η P y‖≤C*(1+|P|+|y|)^(-(N:ℝ)) := by
  obtain ⟨C,hC,hb⟩ := signed N hu
  obtain ⟨B,hB,hjet⟩ := FixedExponentialMultiplier.exists_log_jets hη u₀ u₁ N
  refine ⟨(2*Real.pi)⁻¹*C*B,by positivity,?_⟩
  intro P y hP hy
  rw [ShortExponentialMultiplier.norm_kernel,spectrum_eq_F]
  have hh := hb _ (contDiff_logAmplitude hη) (support_logAmplitude hs) P y B hP hB.le hjet hy
  have h := mul_le_mul_of_nonneg_left hh (show 0≤(2*Real.pi)⁻¹ by positivity)
  refine h.trans_eq ?_
  ring

end DirichletWeylBound.FixedExponentialUpperTail
