module

public import LeanEval.Ore.Lie.POmegaMinus.Frame.NotNegCW
public import LeanEval.Ore.Lie.POmegaMinus.LeviEG.PivotTrans

/-!
# The auxiliary vector `w` for Step A of the pivot avoidance
-/

public section

namespace CFSG.LeanEval.Ore.OmegaMinus

open Matrix

variable {m : ℕ} {K : Type} [Field K]

/-- `x ↦ B(a, x)` as a linear map. -/
@[expose] noncomputable def BfLin (b c : K) {n : ℕ} (a : Idx n → K) : (Idx n → K) →ₗ[K] K where
  toFun := Bf b c a
  map_add' := Bf_add_right a
  map_smul' r x := by simp [Bf_smul_right]

/-- there is `w ∈ W`, `B(a,w) = 0`, `w ∉ K·a`. -/
theorem exists_perp_not_span (b c : K) (hm : 1 ≤ m) (a : Idx (m + 1) → K) :
    ∃ w, IsW w ∧ Bf b c a w = 0 ∧ w ∉ Submodule.span K {a} := by
  classical
  let φ : (Idx (m + 1) → K) →ₗ[K] K × K × K :=
    (LinearMap.proj (R := K) (φ := fun _ : Idx (m + 1) => K) (.inl 0)).prod
      ((LinearMap.proj (R := K) (φ := fun _ : Idx (m + 1) => K) (.inr (.inl 0))).prod (BfLin b c a))
  have hrk := LinearMap.finrank_range_add_finrank_ker φ
  have hr : Module.finrank K (LinearMap.range φ) ≤ 3 := by
    have := Submodule.finrank_le (LinearMap.range φ)
    simpa [Module.finrank_prod] using this
  have hV : Module.finrank K (Idx (m + 1) → K) = 2 * (m + 1) + 2 := by
    simp [Module.finrank_fintype_fun_eq_card]; ring
  by_contra hcon
  push Not at hcon
  have hle : LinearMap.ker φ ≤ Submodule.span K {a} := by
    intro w hw
    have hw' : w (.inl 0) = 0 ∧ w (.inr (.inl 0)) = 0 ∧ Bf b c a w = 0 := by
      have h0 : φ w = 0 := LinearMap.mem_ker.1 hw
      exact ⟨congrArg Prod.fst h0, congrArg (fun p => p.2.1) h0, congrArg (fun p => p.2.2) h0⟩
    exact hcon w ⟨hw'.1, hw'.2.1⟩ hw'.2.2
  have h1 := Submodule.finrank_mono hle
  have h2 : Module.finrank K (Submodule.span K {a}) ≤ 1 := by
    by_cases ha : a = 0
    · subst ha; rw [Submodule.span_zero_singleton, finrank_bot]; norm_num
    · rw [finrank_span_singleton ha]
  omega

/-- The vector `w` needed by Step A. -/
theorem exists_stepA_w [Finite K] (b c : K) (hbc : ∀ s : K, s ^ 2 + b * s + c ≠ 0) (hm : 1 ≤ m)
    (a : Idx (m + 1) → K) (ha : IsW a) (ha0 : a ≠ 0) :
    ∃ w, IsW w ∧ Bf b c a w = Q (m + 1) K b c a * Q (m + 1) K b c w ∧
      ∀ s t : K, s • a + t • w = 0 → s = 0 ∧ t = 0 := by
  by_cases hQa : Q (m + 1) K b c a = 0
  · obtain ⟨w, hw, hB, hn⟩ := exists_perp_not_span b c hm a
    refine ⟨w, hw, by rw [hB, hQa, zero_mul], ?_⟩
    intro s t h
    by_cases ht : t = 0
    · subst ht
      simp only [zero_smul, add_zero] at h
      exact ⟨(smul_eq_zero.1 h).resolve_right ha0, rfl⟩
    · exfalso
      apply hn
      have : w = (-(s / t)) • a := by
        have h' : t • w = -(s • a) := eq_neg_of_add_eq_zero_right h
        calc w = t⁻¹ • (t • w) := by rw [smul_smul, inv_mul_cancel₀ ht, one_smul]
          _ = t⁻¹ • (-(s • a)) := by rw [h']
          _ = (-(s / t)) • a := by rw [smul_neg, smul_smul, div_eq_inv_mul, neg_smul]
      rw [this]
      exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  · obtain ⟨w, hw, hw0, hQw, hB⟩ := exists_sing_perp b c hm a
    refine ⟨w, hw, by rw [hB, hQw, mul_zero], ?_⟩
    intro s t h
    have hq := congrArg (Q (m + 1) K b c) h
    rw [Q_add, Q_smul, Q_smul, hQw, Bf_smul_left, Bf_smul_right, hB] at hq
    have hQ0 : Q (m + 1) K b c (0 : Idx (m + 1) → K) = 0 := by
      have := Q_smul (b := b) (c := c) (0 : K) (0 : Idx (m + 1) → K); simpa using this
    rw [hQ0] at hq
    have hs : s = 0 := by
      have : s ^ 2 * Q (m + 1) K b c a = 0 := by linear_combination hq
      exact pow_eq_zero_iff (two_ne_zero) |>.1 ((mul_eq_zero.1 this).resolve_right hQa)
    subst hs
    simp only [zero_smul, zero_add] at h
    exact ⟨rfl, (smul_eq_zero.1 h).resolve_right hw0⟩

end CFSG.LeanEval.Ore.OmegaMinus
