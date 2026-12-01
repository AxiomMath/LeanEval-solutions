module

public import LeanEval.DirichletWeyl.WeylBoundDraft.ExponentialPhaseBound
import LeanEval.DirichletWeyl.WeylBoundDraft.ExponentialPhaseTail

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
open Complex Set Real
open scoped ContDiff
namespace DirichletWeylBound.ExponentialPhaseEnvelope
open ExponentialPhaseBound ExponentialPhaseTail

lemma inside_weight {P x K : ℝ} (hP : 1 ≤ P) (hx : 0 ≤ x) (hK : 0 ≤ K)
    (h : x ≤ K*P) :
    Real.sqrt (1+x)*(1+x/(1+P))^4 ≤ (1+K)^5*Real.sqrt P := by
  have hP0 : 0 < P := by linarith
  have hratio : 1+x/(1+P) ≤ 1+K := by
    have : x/(1+P) ≤ K := (div_le_iff₀ (by linarith)).mpr (by nlinarith)
    linarith
  have hroot : Real.sqrt (1+x) ≤ (1+K)*Real.sqrt P := by
    calc
      _ ≤ Real.sqrt ((1+K)*P) := Real.sqrt_le_sqrt (by nlinarith)
      _ = Real.sqrt (1+K)*Real.sqrt P := Real.sqrt_mul (by positivity) _
      _ ≤ (1+K)*Real.sqrt P := mul_le_mul_of_nonneg_right (Real.sqrt_le_self_iff.mpr (Or.inr (by linarith))) (Real.sqrt_nonneg _)
  calc
    _ ≤ ((1+K)*Real.sqrt P)*(1+K)^4 :=
      mul_le_mul hroot (pow_le_pow_left₀ (by positivity) hratio 4) (by positivity) (by positivity)
    _ = _ := by ring

lemma outside_weight {P x : ℝ} (hP : 1 ≤ P) (hx : 0 ≤ x) :
    Real.sqrt (1+x)*(1+x/(1+P))^4 ≤ (1+P+x)^5 := by
  have hratio : 1+x/(1+P) ≤ 1+P+x := by
    have : x/(1+P) ≤ x := (div_le_iff₀ (by linarith)).mpr (by nlinarith)
    linarith
  have hroot : Real.sqrt (1+x) ≤ 1+P+x := (Real.sqrt_le_self_iff.mpr (Or.inr (by linarith))).trans (by linarith)
  calc
    _ ≤ (1+P+x)*(1+P+x)^4 :=
      mul_le_mul hroot (pow_le_pow_left₀ (by positivity) hratio 4) (by positivity) (by positivity)
    _ = _ := by ring

/-- Five true amplitude derivatives give the full smooth spectral envelope at scale 1+P. -/
theorem exists_envelope_bound {u₀ u₁ : ℝ} (hu : u₀ < u₁) : ∃ C : ℝ, 0 < C ∧
    ∀ a : ℝ → ℂ, ContDiff ℝ ∞ a → Function.support a ⊆ Icc u₀ u₁ →
    ∀ P t B : ℝ, 1 ≤ P → 0 ≤ B →
      (∀ j ≤ 5, ∀ u ∈ Icc u₀ u₁, ‖iteratedDeriv j a u‖ ≤ B) →
      ‖F P t a‖ ≤ (C*B/(1+|t|)^(1/2 : ℝ))/(1+|t|/(1+P))^4 := by
  obtain ⟨C,hC,hc⟩ := exists_sqrt_bound hu
  obtain ⟨D,hD,hd⟩ := exists_tail_bound 5 hu
  let K : ℝ := 1+2*Real.exp u₁
  have hK : 0 ≤ K := by dsimp [K]; positivity
  refine ⟨C*(1+K)^5+D,by positivity,?_⟩
  intro a ha hs P t B hP hB hab
  have hP0 : 0 < P := by linarith
  have hH : 0 < 1+|t| := by positivity
  have hS : 0 < 1+|t|/(1+P) := by positivity
  have hweight : ‖F P t a‖*(Real.sqrt (1+|t|)*(1+|t|/(1+P))^4) ≤ (C*(1+K)^5+D)*B := by
    by_cases ht : |t| ≤ K*P
    · have hf := hc a ha hs P t B hP hB (fun u hu' => ⟨by simpa using hab 0 (by norm_num) u hu',by simpa using hab 1 (by norm_num) u hu'⟩)
      have hw := inside_weight hP (abs_nonneg t) hK ht
      have hroot : 0 < Real.sqrt P := Real.sqrt_pos.mpr hP0
      have hr : P^(-1/2 : ℝ) = (Real.sqrt P)⁻¹ := by
        rw [show (-1/2 : ℝ) = -(1/2 : ℝ) by ring,Real.rpow_neg hP0.le,Real.sqrt_eq_rpow]
      rw [hr] at hf
      calc
        _ ≤ (C*B*(Real.sqrt P)⁻¹)*((1+K)^5*Real.sqrt P) :=
          mul_le_mul hf hw (by positivity) (by positivity)
        _ = C*(1+K)^5*B := by field_simp
        _ ≤ _ := by nlinarith
    · have hext : t ≤ P*Real.exp u₀/2 ∨ 2*P*Real.exp u₁ ≤ t := by
        by_cases hneg : t ≤ 0
        · exact Or.inl (hneg.trans (by positivity))
        · right
          rw [abs_of_pos (lt_of_not_ge hneg)] at ht
          dsimp [K] at ht
          nlinarith
      have hf := hd a ha hs P t B hP hB hab hext
      have hR : 0 < 1+P+|t| := by positivity
      have hr : (1+P+|t|)^(-(5 : ℝ)) = ((1+P+|t|)^5)⁻¹ := by
        rw [Real.rpow_neg hR.le]
        norm_num
      norm_num only [Nat.cast_ofNat] at hf
      rw [hr] at hf
      calc
        _ ≤ (D*B*((1+P+|t|)^5)⁻¹)*(1+P+|t|)^5 :=
          mul_le_mul hf (outside_weight hP (abs_nonneg t)) (by positivity) (by positivity)
        _ = D*B := by field_simp
        _ ≤ _ := by nlinarith [mul_nonneg (by positivity : 0 ≤ C*(1+K)^5) hB]
  rw [le_div_iff₀ (pow_pos hS 4),le_div_iff₀ (Real.rpow_pos_of_pos hH (1/2))]
  simpa only [← Real.sqrt_eq_rpow,mul_assoc,mul_comm,mul_left_comm] using hweight

/-- Equivalent real-power form of the genuine scale envelope. -/
theorem exists_rpow_envelope_bound {u₀ u₁ : ℝ} (hu : u₀ < u₁) : ∃ C : ℝ, 0 < C ∧
    ∀ a : ℝ → ℂ, ContDiff ℝ ∞ a → Function.support a ⊆ Icc u₀ u₁ →
    ∀ P t B : ℝ, 1 ≤ P → 0 ≤ B →
      (∀ j ≤ 5, ∀ u ∈ Icc u₀ u₁, ‖iteratedDeriv j a u‖ ≤ B) →
      ‖F P t a‖ ≤ C*B*(1+|t|)^(-1/2 : ℝ)*(1+|t|/(1+P))^(-4 : ℝ) := by
  obtain ⟨C,hC,hb⟩ := exists_envelope_bound hu
  refine ⟨C,hC,?_⟩
  intro a ha hs P t B hP hB hab
  have h := hb a ha hs P t B hP hB hab
  convert h using 1
  rw [show (-1/2 : ℝ) = -(1/2 : ℝ) by ring,Real.rpow_neg (by positivity),
    show (-4 : ℝ) = -(4 : ℝ) by ring,Real.rpow_neg (by positivity)]
  norm_num [div_eq_mul_inv]

end DirichletWeylBound.ExponentialPhaseEnvelope
