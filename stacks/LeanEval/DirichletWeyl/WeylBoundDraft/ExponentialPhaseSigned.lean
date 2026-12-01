module

import LeanEval.DirichletWeyl.WeylBoundDraft.ExponentialPhaseCoefficients
import LeanEval.DirichletWeyl.WeylBoundDraft.CompactJetBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import LeanEval.DirichletWeyl.WeylBoundDraft.ExponentialPhaseBound
import LeanEval.DirichletWeyl.WeylBoundDraft.ExponentialPhaseEnvelope

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
open Complex Set Real MeasureTheory
open scoped ContDiff ComplexConjugate
namespace DirichletWeylBound.ExponentialPhaseSigned
open ExponentialPhaseBound

def adjustment (u : ℝ) : ℂ := Complex.exp (-I*(Real.exp u : ℂ))

lemma contDiff_adjustment : ContDiff ℝ ∞ adjustment := by
  exact (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp Real.contDiff_exp)).cexp

lemma exists_adjustment_bound (N : ℕ) (u₀ u₁ : ℝ) : ∃ D : ℝ, 0 < D ∧
    ∀ a : ℝ → ℂ, ContDiff ℝ ∞ a → ∀ B : ℝ, 0 ≤ B →
      (∀ j ≤ N, ∀ u ∈ Icc u₀ u₁, ‖iteratedDeriv j a u‖ ≤ B) →
      ∀ j ≤ N, ∀ u ∈ Icc u₀ u₁, ‖iteratedDeriv j (fun u => adjustment u*a u) u‖ ≤ D*B := by
  obtain ⟨K,hK,hk⟩ := CompactJetBounds.exists_jet_bound contDiff_adjustment (isCompact_Icc (a := u₀) (b := u₁)) N
  refine ⟨2^N*K,by positivity,?_⟩
  intro a ha B hB hb j hj u hu
  have h := ExponentialPhaseCoefficients.norm_iteratedDeriv_mul_le isOpen_univ
    contDiff_adjustment.contDiffOn ha.contDiffOn (mem_univ u) j
  calc
    _ ≤ ∑ i ∈ Finset.range (j+1), (j.choose i : ℝ)*‖iteratedDeriv i adjustment u‖*‖iteratedDeriv (j-i) a u‖ := h
    _ ≤ ∑ i ∈ Finset.range (j+1), (j.choose i : ℝ)*K*B := by
      apply Finset.sum_le_sum
      intro i hi
      have hiN : i ≤ N := by have := Finset.mem_range.mp hi; omega
      have hki : ‖iteratedDeriv i adjustment u‖ ≤ K := by simpa only [norm_iteratedFDeriv_eq_norm_iteratedDeriv] using hk i hiN u hu
      exact mul_le_mul (mul_le_mul_of_nonneg_left hki (by positivity)) (hb _ (by omega) u hu) (norm_nonneg _) (by positivity)
    _ = (2:ℝ)^j*K*B := by rw [← Finset.sum_mul,← Finset.sum_mul,← Nat.cast_sum,Nat.sum_range_choose,Nat.cast_pow,Nat.cast_ofNat]
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hj) (by linarith)) hB

lemma F_eq_shifted (P t : ℝ) (a : ℝ → ℂ) :
    F P t a = F (P+1) t (fun u => adjustment u*a u) := by
  unfold F
  apply integral_congr_ae
  filter_upwards [] with u
  rw [adjustment,← mul_assoc,← Complex.exp_add]
  congr 2
  simp only [phase]
  push_cast
  ring

lemma scale_comparison {P x : ℝ} (hP : 0 ≤ P) (hx : 0 ≤ x) :
    (1+x/(1+P))^4 ≤ 16*(1+x/(1+(P+1)))^4 := by
  have h : 1+x/(1+P) ≤ 2*(1+x/(1+(P+1))) := by
    apply (mul_le_mul_iff_left₀ (by positivity : 0 < (1+P)*(1+(P+1)))).mp
    field_simp
    nlinarith
  have hh := pow_le_pow_left₀ (by positivity) h 4
  norm_num [mul_pow] at hh ⊢
  exact hh

/-- The full envelope includes P=0, by a fixed smooth phase adjustment. -/
theorem exists_nonneg_envelope {u₀ u₁ : ℝ} (hu : u₀ < u₁) : ∃ C : ℝ, 0 < C ∧
    ∀ a : ℝ → ℂ, ContDiff ℝ ∞ a → Function.support a ⊆ Icc u₀ u₁ →
    ∀ P t B : ℝ, 0 ≤ P → 0 ≤ B →
      (∀ j ≤ 5, ∀ u ∈ Icc u₀ u₁, ‖iteratedDeriv j a u‖ ≤ B) →
      ‖F P t a‖ ≤ (C*B/(1+|t|)^(1/2 : ℝ))/(1+|t|/(1+P))^4 := by
  obtain ⟨C,hC,hc⟩ := ExponentialPhaseEnvelope.exists_envelope_bound hu
  obtain ⟨D,hD,hd⟩ := exists_adjustment_bound 5 u₀ u₁
  refine ⟨16*C*D,by positivity,?_⟩
  intro a ha hs P t B hP hB hb
  have hsupport : Function.support (fun u => adjustment u*a u) ⊆ Icc u₀ u₁ := by
    intro u hu'; exact hs (by intro hz; exact hu' (by simp only [hz,mul_zero]))
  have h := hc _ (contDiff_adjustment.mul ha) hsupport (P+1) t (D*B) (by linarith) (by positivity) (hd a ha B hB hb)
  rw [← F_eq_shifted] at h
  apply h.trans
  have hscale := scale_comparison hP (abs_nonneg t)
  have hH : 0 < (1+|t|)^(1/2 : ℝ) := by positivity
  have hS : 0 < (1+|t|/(1+P))^4 := by positivity
  have hS' : 0 < (1+|t|/(1+(P+1)))^4 := by positivity
  apply (div_le_div_iff₀ hS' hS).mpr
  have hh := mul_le_mul_of_nonneg_left hscale (by positivity : 0 ≤ C*(D*B)/(1+|t|)^(1/2 : ℝ))
  convert hh using 1; ring

lemma iteratedDeriv_conj (n : ℕ) {a : ℝ → ℂ} (ha : ContDiff ℝ ∞ a) (u : ℝ) :
    iteratedDeriv n (fun u => conj (a u)) u = conj (iteratedDeriv n a u) := by
  have h := Complex.conjCLE.toContinuousLinearMap.iteratedFDeriv_comp_left (ha.contDiffAt) (x := u) (i := n) (by simp)
  exact congrArg (fun f => f (fun _ => (1:ℝ))) h

lemma F_conj (P t : ℝ) (a : ℝ → ℂ) :
    F (-P) (-t) (fun u => conj (a u)) = conj (F P t a) := by
  rw [F,F,← integral_conj]
  apply integral_congr_ae
  filter_upwards [] with u
  rw [map_mul,← Complex.exp_conj]
  congr 2
  simp only [phase,Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_neg,map_mul,map_sub,Complex.conj_ofReal,Complex.conj_I]
  ring

/-- All real signed phases, including the small-parameter regime, with unchanged finite jet order. -/
theorem exists_envelope {u₀ u₁ : ℝ} (hu : u₀ < u₁) : ∃ C : ℝ, 0 < C ∧
    ∀ a : ℝ → ℂ, ContDiff ℝ ∞ a → Function.support a ⊆ Icc u₀ u₁ →
    ∀ P t B : ℝ, 0 ≤ B →
      (∀ j ≤ 5, ∀ u ∈ Icc u₀ u₁, ‖iteratedDeriv j a u‖ ≤ B) →
      ‖F P t a‖ ≤ (C*B/(1+|t|)^(1/2 : ℝ))/(1+|t|/(1+|P|))^4 := by
  obtain ⟨C,hC,hc⟩ := exists_nonneg_envelope hu
  refine ⟨C,hC,?_⟩
  intro a ha hs P t B hB hb
  by_cases hP : 0 ≤ P
  · simpa only [abs_of_nonneg hP] using hc a ha hs P t B hP hB hb
  · have ha' : ContDiff ℝ ∞ (fun u => conj (a u)) := Complex.conjCLE.contDiff.comp ha
    have hs' : Function.support (fun u => conj (a u)) ⊆ Icc u₀ u₁ := by
      intro u hu'; exact hs (by simpa using hu')
    have h := hc _ ha' hs' (-P) (-t) B (by linarith) hB (by
      intro j hj u hu'
      rw [iteratedDeriv_conj j ha,Complex.norm_conj]
      exact hb j hj u hu')
    simpa only [F_conj,Complex.norm_conj,abs_neg,abs_of_neg (lt_of_not_ge hP)] using h

end DirichletWeylBound.ExponentialPhaseSigned
