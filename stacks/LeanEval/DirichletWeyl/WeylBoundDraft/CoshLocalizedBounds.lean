module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CoshNormalForm
public import LeanEval.DirichletWeyl.WeylBoundDraft.CoshStationaryPhase
public import Mathlib.Analysis.Calculus.ContDiff.Bounds

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex MeasureTheory Set Filter
open scoped Topology ContDiff FourierTransform
namespace DirichletWeylBound.CoshLocalizedBounds
open CoshNormalForm CoshStationaryPhase

def multiplier : SchwartzMap ℝ ℂ := localizedSchwartz (fun _ => 1) contDiff_const

lemma localized_eq_multiplier (g : ℝ → ℂ) :
    localized g = fun u => multiplier u * g (invCoord u) := by
  funext u
  simp only [multiplier, localizedSchwartz_apply, localized]
  ring

lemma exists_coord_deriv_bound (n : ℕ) : ∃ D : ℝ, 1 ≤ D ∧
    ∀ i ≤ n, ∀ u ∈ tsupport multiplier, ‖iteratedFDeriv ℝ i invCoord u‖ ≤ D := by
  have hc : Continuous (fun u : ℝ => ∑ i ∈ Finset.range (n + 1),
      ‖iteratedFDeriv ℝ i invCoord u‖) := by
    apply continuous_finsetSum
    intro i _
    exact (contDiff_invCoord.continuous_iteratedFDeriv (by simp)).norm
  obtain ⟨R, hR⟩ := (localized_compact (fun _ => (1 : ℂ))).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max 1 R, le_max_left _ _, fun i hi u hu => ?_⟩
  have hsum : ‖iteratedFDeriv ℝ i invCoord u‖ ≤
      ∑ j ∈ Finset.range (n + 1), ‖iteratedFDeriv ℝ j invCoord u‖ :=
    Finset.single_le_sum (fun j _ => norm_nonneg (iteratedFDeriv ℝ j invCoord u)) (show i ∈ Finset.range (n + 1) from Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
  exact hsum.trans ((le_abs_self _).trans ((hR u hu).trans (le_max_right _ _)))

lemma exists_localized_deriv_integral_bound (n : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ (g : ℝ → ℂ), ContDiff ℝ ∞ g → ∀ B : ℝ, 0 ≤ B →
      (∀ i ≤ n, ∀ v, ‖iteratedFDeriv ℝ i g v‖ ≤ B) →
      (∫ u : ℝ, ‖iteratedFDeriv ℝ n (localized g) u‖) ≤ C * B := by
  obtain ⟨D, hD, hbound⟩ := exists_coord_deriv_bound n
  let a (i : ℕ) : ℝ := (n.choose i : ℝ) * (n-i).factorial * D ^ (n-i)
  let C : ℝ := ∑ i ∈ Finset.range (n + 1), a i * ∫ u : ℝ, ‖iteratedFDeriv ℝ i multiplier u‖
  have ha (i : ℕ) : 0 ≤ a i := by dsimp [a]; positivity
  have hC : 0 ≤ C := Finset.sum_nonneg (fun i _ => mul_nonneg (ha i) (integral_nonneg (fun _ => norm_nonneg _)))
  refine ⟨C + 1, by positivity, fun g hg B hB hb => ?_⟩
  have hpoint (u : ℝ) : ‖iteratedFDeriv ℝ n (localized g) u‖ ≤
      (∑ i ∈ Finset.range (n + 1), a i * ‖iteratedFDeriv ℝ i multiplier u‖) * B := by
    rw [localized_eq_multiplier]
    apply (norm_iteratedFDeriv_mul_le (multiplier.smooth ⊤)
      (hg.comp contDiff_invCoord) u (by simp)).trans
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i hi
    by_cases hu : u ∈ tsupport multiplier
    · have hc : ‖iteratedFDeriv ℝ (n-i) (g ∘ invCoord) u‖ ≤ (n-i).factorial * B * D ^ (n-i) :=
        norm_iteratedFDeriv_comp_le hg contDiff_invCoord (by simp) u
          (fun j hj => hb j (hj.trans (Nat.sub_le _ _)) _)
          (fun j hj hjn => (hbound j (hjn.trans (Nat.sub_le _ _)) u hu).trans
            (le_self_pow₀ hD (by omega)))
      calc
        _ ≤ (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i multiplier u‖ *
            ((n-i).factorial * B * D ^ (n-i)) := mul_le_mul_of_nonneg_left hc (by positivity)
        _ = _ := by dsimp [a]; ring
    · have hz : iteratedFDeriv ℝ i multiplier u = 0 := by
        exact Function.notMem_support.mp (fun h => hu ((support_iteratedFDeriv_subset i) h))
      simp only [hz, norm_zero, mul_zero, zero_mul, le_refl]
  have hi (i : ℕ) : Integrable (fun u : ℝ => ‖iteratedFDeriv ℝ i multiplier u‖) := by
    simpa only [pow_zero, one_mul] using multiplier.integrable_pow_mul_iteratedFDeriv volume 0 i
  have hr : Integrable (fun u : ℝ =>
      (∑ i ∈ Finset.range (n + 1), a i * ‖iteratedFDeriv ℝ i multiplier u‖) * B) :=
    (integrable_finsetSum _ (fun i _ => (hi i).const_mul (a i))).mul_const B
  calc
    _ ≤ ∫ u : ℝ, (∑ i ∈ Finset.range (n + 1), a i * ‖iteratedFDeriv ℝ i multiplier u‖) * B :=
      integral_mono_of_nonneg (Eventually.of_forall (fun _ => norm_nonneg _)) hr
        (Eventually.of_forall hpoint)
    _ = C * B := by
      rw [integral_mul_const, integral_finsetSum _ (fun i _ => (hi i).const_mul (a i))]
      simp only [integral_const_mul, C]
    _ ≤ (C+1)*B := by nlinarith

def derivativeMass (H : SchwartzMap ℝ ℂ) (n : ℕ) : ℝ :=
  ∫ u : ℝ, ‖iteratedFDeriv ℝ n H u‖

lemma fourier_power_bound (H : SchwartzMap ℝ ℂ) (n : ℕ) (ξ : ℝ) :
    ‖ξ‖ ^ n * ‖(𝓕 H) ξ‖ ≤ 2 ^ n * ∑ i ∈ Finset.range (n + 1), derivativeMass H i := by
  have h := Real.pow_mul_norm_iteratedFDeriv_fourier_le (K := ⊤) (N := ⊤) (H.smooth ⊤)
    (fun k i _ _ => H.integrable_pow_mul_iteratedFDeriv volume k i)
    (k := 0) (n := n) (by simp) (by simp) ξ
  simp [Function.Embedding.sectR_apply] at h
  exact h

lemma exists_secondMoment_bound : ∃ C : ℝ, 0 < C ∧
    ∀ (H : SchwartzMap ℝ ℂ) (B : ℝ), 0 ≤ B →
      (∀ i ≤ 4, derivativeMass H i ≤ B) → secondMoment H ≤ C * B := by
  let J : ℝ := ∫ ξ : ℝ, (1 + ‖ξ‖) ^ (-2 : ℝ)
  have hJ : 0 ≤ J := integral_nonneg (fun _ => Real.rpow_nonneg (by positivity) _)
  refine ⟨324 * (J + 1), by positivity, fun H B hB hb => ?_⟩
  have h₀ (ξ : ℝ) : ‖(𝓕 H) ξ‖ ≤ B := by
    have h := fourier_power_bound H 0 ξ
    simp only [pow_zero, one_mul, Nat.zero_add, Finset.range_one, Finset.sum_singleton] at h
    exact h.trans (hb 0 (by omega))
  have h₄ (ξ : ℝ) : ‖ξ‖ ^ 4 * ‖(𝓕 H) ξ‖ ≤ 80 * B := by
    apply (fourier_power_bound H 4 ξ).trans
    calc
      _ ≤ 2 ^ 4 * ∑ _i ∈ Finset.range (4 + 1), B := by
        gcongr with i hi
        exact hb i (by have := Finset.mem_range.mp hi; omega)
      _ = _ := by norm_num; ring
  have hpoint (ξ : ℝ) : ξ ^ 2 * ‖(𝓕 H) ξ‖ ≤
      324 * B * (1 + ‖ξ‖) ^ (-2 : ℝ) := by
    have h := pow_mul_le_of_le_of_pow_mul_le (k := 2) (l := 2)
      (norm_nonneg ξ) (norm_nonneg ((𝓕 H) ξ)) (h₀ ξ) (h₄ ξ)
    calc
      _ ≤ 2 ^ 2 * (B + 80 * B) * (1 + ‖ξ‖) ^ (-2 : ℝ) := by
        simpa only [Real.norm_eq_abs, sq_abs, Nat.cast_ofNat] using h
      _ = _ := by ring
  have hi : Integrable (fun ξ : ℝ => (1 + ‖ξ‖) ^ (-2 : ℝ)) :=
    integrable_one_add_norm (by norm_num : (Module.finrank ℝ ℝ : ℝ) < 2)
  calc
    secondMoment H ≤ ∫ ξ : ℝ, 324 * B * (1 + ‖ξ‖) ^ (-2 : ℝ) :=
      integral_mono (integrable_secondMoment H) (hi.const_mul _) hpoint
    _ = 324 * B * J := by rw [integral_const_mul]
    _ ≤ 324 * (J + 1) * B := by nlinarith

lemma exists_localized_secondMoment_bound : ∃ C : ℝ, 0 < C ∧
    ∀ (g : ℝ → ℂ) (hg : ContDiff ℝ ∞ g) (B : ℝ), 0 ≤ B →
      (∀ i ≤ 4, ∀ v, ‖iteratedFDeriv ℝ i g v‖ ≤ B) →
        secondMoment (localizedSchwartz g hg) ≤ C * B := by
  choose c hc hb using exists_localized_deriv_integral_bound
  let D : ℝ := ∑ i ∈ Finset.range 5, c i
  have hD : 0 < D := Finset.sum_pos (fun i _ => hc i) (by simp)
  have hcD (i : ℕ) (hi : i ≤ 4) : c i ≤ D :=
    Finset.single_le_sum (fun j _ => (hc j).le)
      (show i ∈ Finset.range 5 from Finset.mem_range.mpr (by omega))
  obtain ⟨C, hC, hM⟩ := exists_secondMoment_bound
  refine ⟨C * D, mul_pos hC hD, fun g hg B hB hbounds => ?_⟩
  apply (hM (localizedSchwartz g hg) (D * B) (mul_nonneg hD.le hB) ?_).trans_eq
    (mul_assoc _ _ _).symm
  intro i hi
  exact (hb i g hg B hB (fun j hj v => hbounds j (hj.trans hi) v)).trans
    (mul_le_mul_of_nonneg_right (hcD i hi) hB)

end DirichletWeylBound.CoshLocalizedBounds
