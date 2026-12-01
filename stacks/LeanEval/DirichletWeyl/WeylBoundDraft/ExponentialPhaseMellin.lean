module

public import LeanEval.DirichletWeyl.WeylBoundDraft.ExponentialPhaseSigned
public import LeanEval.DirichletWeyl.WeylBoundDraft.OneDimensionalMellin
public import LeanEval.DirichletWeyl.WeylBoundDraft.CubicPhaseMellin
import LeanEval.DirichletWeyl.WeylBoundDraft.ExponentialPhaseEnvelope
import LeanEval.DirichletWeyl.WeylBoundDraft.ExponentialPhaseTail

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Set MeasureTheory
open scoped ContDiff
namespace DirichletWeylBound.ExponentialPhaseMellin
open ExponentialPhaseBound CubicPhaseMellin OneDimensionalMellin

/-- The cutoff in logarithmic coordinates, whose actual finite derivatives control the bound. -/
def logAmplitude (η : ℝ → ℂ) (u : ℝ) : ℂ := η (Real.exp u)

lemma contDiff_logAmplitude {η : ℝ → ℂ} (hη : ContDiff ℝ ∞ η) :
    ContDiff ℝ ∞ (logAmplitude η) := hη.comp Real.contDiff_exp

lemma support_logAmplitude {η : ℝ → ℂ} {u₀ u₁ : ℝ}
    (hs : Function.support η ⊆ Icc (Real.exp u₀) (Real.exp u₁)) :
    Function.support (logAmplitude η) ⊆ Icc u₀ u₁ := by
  intro u hu
  have h := hs hu
  exact ⟨Real.exp_le_exp.mp h.1,Real.exp_le_exp.mp h.2⟩

/-- Exact Fourier/Mellin sign: the separated spectrum at -t is the actual exponential phase. -/
theorem spectrum_eq_F (η : ℝ → ℂ) (P t : ℝ) :
    spectrum (phaseProfile η P) (-t) = F P t (logAmplitude η) := by
  rw [OneDimensionalMellin.spectrum,ProductMellin.verticalSpectrum,ProductMellin.mellin_eq_logIntegral,integral_point]
  rw [F,← integral_neg_eq_self (fun u : ℝ => Complex.exp (I*(phase P t u : ℂ))*logAmplitude η u)]
  apply integral_congr_ae
  filter_upwards [] with u
  simp only [ProductMellin.verticalLine,point,OneDimensionalMellin.lift,ProductMellin.expPoint,
    Fin.sum_univ_one,Complex.ofReal_zero,zero_add,phaseProfile,logAmplitude]
  rw [mul_left_comm,← Complex.exp_add,mul_comm (η _)]
  congr 2
  simp only [ExponentialPhaseBound.phase]
  push_cast
  ring

/-- The identical bound concerns Mathlib's genuine positive-half-line Mellin transform. -/
theorem mellin_eq_F (η : ℝ → ℂ) (P t : ℝ) :
    _root_.mellin (phaseProfile η P) ((-t : ℂ)*I) = F P t (logAmplitude η) := by
  simpa only [spectrum_eq_scalar,Complex.ofReal_neg] using spectrum_eq_F η P t

/-- Uniform Mellin envelope with true logarithmic amplitude derivatives through five. -/
theorem exists_mellin_envelope {u₀ u₁ : ℝ} (hu : u₀ < u₁) : ∃ C : ℝ, 0 < C ∧
    ∀ η : ℝ → ℂ, ContDiff ℝ ∞ η → Function.support η ⊆ Icc (Real.exp u₀) (Real.exp u₁) →
    ∀ P t B : ℝ, 1 ≤ P → 0 ≤ B →
      (∀ j ≤ 5, ∀ u ∈ Icc u₀ u₁, ‖iteratedDeriv j (logAmplitude η) u‖ ≤ B) →
      ‖_root_.mellin (phaseProfile η P) ((-t : ℂ)*I)‖ ≤
        (C*B/(1+|t|)^(1/2 : ℝ))/(1+|t|/(1+P))^4 := by
  obtain ⟨C,hC,hb⟩ := ExponentialPhaseEnvelope.exists_envelope_bound hu
  refine ⟨C,hC,?_⟩
  intro η hη hs P t B hP hB hab
  rw [mellin_eq_F]
  exact hb _ (contDiff_logAmplitude hη) (support_logAmplitude hs) P t B hP hB hab

/-- Uniform rapid Mellin tails outside the buffered stationary interval. -/
theorem exists_mellin_tail (N : ℕ) {u₀ u₁ : ℝ} (hu : u₀ < u₁) : ∃ C : ℝ, 0 < C ∧
    ∀ η : ℝ → ℂ, ContDiff ℝ ∞ η → Function.support η ⊆ Icc (Real.exp u₀) (Real.exp u₁) →
    ∀ P t B : ℝ, 1 ≤ P → 0 ≤ B →
      (∀ j ≤ N, ∀ u ∈ Icc u₀ u₁, ‖iteratedDeriv j (logAmplitude η) u‖ ≤ B) →
      (t ≤ P*Real.exp u₀/2 ∨ 2*P*Real.exp u₁ ≤ t) →
      ‖_root_.mellin (phaseProfile η P) ((-t : ℂ)*I)‖ ≤ C*B*(1+P+|t|)^(-(N : ℝ)) := by
  obtain ⟨C,hC,hb⟩ := ExponentialPhaseTail.exists_tail_bound N hu
  refine ⟨C,hC,?_⟩
  intro η hη hs P t B hP hB hab ht
  rw [mellin_eq_F]
  exact hb _ (contDiff_logAmplitude hη) (support_logAmplitude hs) P t B hP hB hab ht

/-- The signed phase spectrum at its exact Mellin sign, with scale 1+abs(P), including P=0. -/
theorem exists_signed_spectrum_envelope {u₀ u₁ : ℝ} (hu : u₀ < u₁) : ∃ C : ℝ, 0 < C ∧
    ∀ η : ℝ → ℂ, ContDiff ℝ ∞ η → Function.support η ⊆ Icc (Real.exp u₀) (Real.exp u₁) →
    ∀ P t B : ℝ, 0 ≤ B →
      (∀ j ≤ 5, ∀ u ∈ Icc u₀ u₁, ‖iteratedDeriv j (logAmplitude η) u‖ ≤ B) →
      ‖OneDimensionalMellin.spectrum (phaseProfile η P) (-t)‖ ≤
        (C*B/(1+|t|)^(1/2 : ℝ))/(1+|t|/(1+|P|))^4 := by
  obtain ⟨C,hC,hb⟩ := ExponentialPhaseSigned.exists_envelope hu
  refine ⟨C,hC,?_⟩
  intro η hη hs P t B hB hab
  rw [spectrum_eq_F]
  exact hb _ (contDiff_logAmplitude hη) (support_logAmplitude hs) P t B hB hab

end DirichletWeylBound.ExponentialPhaseMellin
