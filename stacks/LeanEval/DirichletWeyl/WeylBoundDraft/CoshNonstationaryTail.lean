module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CoshNonstationaryIntegral
public import LeanEval.DirichletWeyl.WeylBoundDraft.CoshLocalizedPlus

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Set Filter MeasureTheory
open scoped Topology ContDiff
namespace DirichletWeylBound.CoshNonstationaryTail
open CoshTailCoefficients CoshTailAmplitudes CoshNonstationaryIntegral CoshLocalizedAmplitude

lemma cosine_eq_phases (x v : ℝ) :
    (Real.cos (x*Real.cosh v) : ℂ) = (1/2 : ℂ)*(phase x v+phase (-x) v) := by
  rw [Complex.ofReal_cos, Complex.cos]
  simp only [phase, Complex.ofReal_mul, Complex.ofReal_neg]
  have h₁ : (x : ℂ)*Real.cosh v*I = I*x*Real.cosh v := by ring
  have h₂ : -((x : ℂ)*Real.cosh v)*I = I*(-x)*Real.cosh v := by ring
  rw [h₁,h₂]
  simp only [mul_assoc]
  ring

lemma integral_complement_restrict (g : ℝ → ℂ) (x : ℝ) :
    (∫ v in Ioi (0 : ℝ), complement v*g v*(Real.cos (x*Real.cosh v) : ℂ)) =
      ∫ v in Ioi (1/2 : ℝ), complement v*g v*(Real.cos (x*Real.cosh v) : ℂ) := by
  apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
    (fun v hv => by change (1/2 : ℝ) < v at hv; change 0 < v; linarith)
  intro v hv
  have h₁ : 0 < v := hv.1
  have h₂ : v ≤ (1/2 : ℝ) := le_of_not_gt hv.2
  rw [complement_zero (by rw [abs_of_pos h₁]; linarith), zero_mul, zero_mul]

lemma exists_cosine_tail_bound (N : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ (g : ℝ → ℂ), ContDiffOn ℝ ∞ g (Ioi 0) → ∀ B : ℝ, 0 ≤ B →
      (∀ j ≤ N, ∀ v : ℝ, (1/2 : ℝ) ≤ v →
        ‖iteratedDeriv j g v‖ ≤ B*Real.exp (-v/2)) → ∀ x : ℝ, x ≠ 0 →
      ‖∫ v in Ioi (0 : ℝ), complement v*g v*(Real.cos (x*Real.cosh v) : ℂ)‖ ≤ C*B/|x|^N := by
  obtain ⟨C,hC,hb⟩ := exists_integral_decay_bound N
  obtain ⟨D,hD,hDb⟩ := exists_tailJet_deriv_bound 0 0
  refine ⟨C,hC,fun g hg B hB hgb x hx => ?_⟩
  have hi (u : ℝ) : IntegrableOn (fun v => phase u v*tailJet 0 g v) (Ioi (1/2 : ℝ)) := by
    apply integrable_of_decay ((continuous_phase u).continuousOn.mul
      ((contDiffOn_tailJet 0 hg).continuousOn.mono
        (fun v hv => by change (1/2 : ℝ) < v at hv; change 0 < v; linarith))) (mul_nonneg hD.le hB)
    intro v hv
    change ‖phase u v*tailJet 0 g v‖ ≤ _
    simp only [norm_mul, norm_phase, one_mul]
    exact hDb g hg B hB (fun j hj v hv => hgb j (by omega) v hv) v hv
  rw [integral_complement_restrict]
  have he : (∫ v in Ioi (1/2 : ℝ), complement v*g v*(Real.cos (x*Real.cosh v) : ℂ)) =
      (1/2 : ℂ)*((∫ v in Ioi (1/2 : ℝ), phase x v*tailJet 0 g v)+
        (∫ v in Ioi (1/2 : ℝ), phase (-x) v*tailJet 0 g v)) := by
    rw [← integral_add (hi x) (hi (-x)), ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [] with v
    rw [cosine_eq_phases]
    simp only [tailJet]
    ring
  rw [he, norm_mul]
  have hhalf : ‖(1/2 : ℂ)‖ = (1/2 : ℝ) := by norm_num
  rw [hhalf]
  have hneg := hb g hg B hB hgb (-x) (neg_ne_zero.mpr hx)
  rw [abs_neg] at hneg
  calc
    _ ≤ (1/2 : ℝ)*(‖∫ v in Ioi (1/2 : ℝ), phase x v*tailJet 0 g v‖+
        ‖∫ v in Ioi (1/2 : ℝ), phase (-x) v*tailJet 0 g v‖) :=
      mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)
    _ ≤ (1/2 : ℝ)*(C*B/|x|^N+C*B/|x|^N) :=
      mul_le_mul_of_nonneg_left (add_le_add (hb g hg B hB hgb x hx) hneg) (by norm_num)
    _ = _ := by ring

lemma exists_normalized_deriv_decay (N l m : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (T y₁ y₂ : ℝ),
      1 ≤ T → 0 < y₁ → 0 < y₂ → ∀ j ≤ N, ∀ v : ℝ, (1/2 : ℝ) ≤ v →
      ‖iteratedDeriv j (normalizedAmplitude χ l m T y₁ y₂) v‖ ≤ C*T^N*Real.exp (-v/2) := by
  choose c hc hb using fun j => PlusCoshAmplitude.exists_jet_bound j l m
  let C : ℝ := ∑ j ∈ Finset.range (N+1), c j
  have hC : 0 < C := Finset.sum_pos (fun j _ => hc j) (by simp)
  refine ⟨C,hC,fun {q} χ T y₁ y₂ hT hy₁ hy₂ j hj v hv => ?_⟩
  rw [normalizedAmplitude_eq_jet χ l m hT hy₁ hy₂,
    PlusCoshAmplitude.iteratedDeriv_jet_v χ j l m hT hy₁ hy₂]
  have h := hb j χ T y₁ y₂ v hT hy₁ hy₂
  rw [abs_of_nonneg (show 0 ≤ v by linarith)] at h
  apply h.trans
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  apply mul_le_mul _ (pow_le_pow_right₀ hT hj) (by positivity) hC.le
  exact Finset.single_le_sum (fun i _ => (hc i).le) (Finset.mem_range.mpr (by omega))

def normalizedTail {q : ℕ} (χ : DirichletCharacter ℂ q) (l m : ℕ) (T y₁ y₂ x : ℝ) : ℂ :=
  (4/(Real.pi : ℂ))*(T : ℂ)^2*∫ v in Ioi (0 : ℝ),
    complement v*normalizedAmplitude χ l m T y₁ y₂ v*(Real.cos (x*Real.cosh v) : ℂ)

lemma normalizedTail_zero {q : ℕ} (χ : DirichletCharacter ℂ q) (T y₁ y₂ x : ℝ) :
    normalizedTail χ 0 0 T y₁ y₂ x = CoshLocalizedPlus.complementaryTail χ T y₁ y₂ x := by
  simp only [normalizedTail, normalizedAmplitude_zero, complement, CoshLocalizedPlus.complementaryTail]

lemma exists_normalizedTail_bound (N l m : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (T y₁ y₂ x : ℝ),
      1 ≤ T → 0 < y₁ → 0 < y₂ → 0 < x →
      ‖normalizedTail χ l m T y₁ y₂ x‖ ≤ C*T^(N+2)*x^(-(N : ℝ)) := by
  obtain ⟨A,hA,hAb⟩ := exists_cosine_tail_bound N
  obtain ⟨B,hB,hBb⟩ := exists_normalized_deriv_decay N l m
  refine ⟨(4/Real.pi)*A*B,by positivity,fun {q} χ T y₁ y₂ x hT hy₁ hy₂ hx => ?_⟩
  have hT0 : 0 ≤ T := le_trans (by norm_num) hT
  have hn : ‖(4/(Real.pi : ℂ))*(T : ℂ)^2‖ = (4/Real.pi)*T^2 := by
    simp only [norm_mul, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hT0, abs_of_pos Real.pi_pos]
    norm_num
  rw [normalizedTail, norm_mul, hn]
  have h := hAb _ (contDiff_normalizedAmplitude χ l m hT hy₁ hy₂).contDiffOn (B*T^N)
    (by positivity) (hBb χ T y₁ y₂ hT hy₁ hy₂) x hx.ne'
  calc
    _ ≤ ((4/Real.pi)*T^2)*(A*(B*T^N)/|x|^N) :=
      mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by rw [abs_of_pos hx, Real.rpow_neg hx.le, Real.rpow_natCast, pow_add]; ring

lemma exists_complementaryTail_bound (N : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (T y₁ y₂ x : ℝ),
      1 ≤ T → 0 < y₁ → 0 < y₂ → 0 < x →
      ‖CoshLocalizedPlus.complementaryTail χ T y₁ y₂ x‖ ≤ C*T^(N+2)*x^(-(N : ℝ)) := by
  simpa only [normalizedTail_zero] using exists_normalizedTail_bound N 0 0

end DirichletWeylBound.CoshNonstationaryTail
