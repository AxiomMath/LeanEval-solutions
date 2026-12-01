module

public import Mathlib
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.U.Field
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.A.SurClasses

/-!
# The scalar choices `λₖ ∈ Fix σ` for the Siegel radical (node `lfU-sur`)
-/

public section

namespace NikolovSegal.Quasisimple.LargeField.U

open CFSG.ClassicalGroups.Unitary NikolovSegal.Quasisimple.LargeField.A

/-- `diag(u, 1, …, 1)` as a function. -/
@[expose] def dvec {F : Type*} [Field F] {m : ℕ} (u : F) : Fin (m + 1) → F :=
  Function.update 1 0 u

theorem dvec_zero {F : Type*} [Field F] {m : ℕ} (u : F) : (dvec u : Fin (m + 1) → F) 0 = u := by
  simp [dvec]

theorem dvec_ne {F : Type*} [Field F] {m : ℕ} (u : F) {a : Fin (m + 1)} (h : a ≠ 0) :
    (dvec u : Fin (m + 1) → F) a = 1 := by
  simp [dvec, h]

theorem natCard_eq_sq {F : Type} [Field F] [Finite F] {σ : F ≃+* F} (hσ : IsUnitaryInvolution σ) :
    Nat.card F = Nat.card (fixSub σ) ^ 2 := by
  rw [Module.natCard_eq_pow_finrank (K := fixSub σ) (V := F), finrank_fixSub hσ]

/-- Off-diagonal scalars (`sur_classes_b`, two classes: `a = 0` or not). -/
theorem off_lam : ∃ K₀ L₀ : ℕ, ∀ (F : Type) [Field F] [Finite F] (σ : F ≃+* F),
    IsUnitaryInvolution σ → K₀ < Nat.card F → ∀ (m : ℕ) (u : Fin (2 * L₀) → Fˣ)
    (φ : Fin (2 * L₀) → (F ≃+* F)),
    ∃ lam : Fin (2 * L₀) → F, (∀ k, σ (lam k) = lam k ∧ lam k ≠ 0) ∧
      ∀ a b : Fin (m + 1), a < b → ∀ y : F, ∃ t : Fin (2 * L₀) → F,
        y = ∑ k, ((dvec (u k : F) : Fin (m + 1) → F) a * σ ((dvec (u k : F) : Fin (m + 1) → F) b) *
          lam k ^ 2 * φ k (t k) - t k) := by
  obtain ⟨K₁, L₀, h⟩ := sur_classes_b 2 2
  refine ⟨K₁ ^ 2, L₀, fun F _ _ σ hσ hK m u φ => ?_⟩
  have hF := natCard_eq_sq hσ
  have hKb : K₁ < Nat.card (fixSub σ) := by
    by_contra hle
    rw [not_lt] at hle
    have : Nat.card F ≤ K₁ ^ 2 := by rw [hF]; exact Nat.pow_le_pow_left hle 2
    omega
  obtain ⟨lam, hlam, hsol⟩ := h F (fixSub σ) (finrank_fixSub hσ) hKb φ
    (fun k b => if b = 0 then 1 else (u k : F)) (fun k b => by split_ifs <;> simp)
    (fun _ _ => 2) (fun _ _ => by norm_num)
  refine ⟨lam, fun k => ⟨(hlam k).1, (hlam k).2⟩, fun a b hab y => ?_⟩
  have hb0 : b ≠ 0 := by
    intro h0; subst h0; exact absurd hab (not_lt.mpr (Fin.zero_le _))
  obtain ⟨t, ht⟩ := hsol (if a = 0 then 1 else 0) y
  refine ⟨t, ?_⟩
  rw [ht]
  apply Finset.sum_congr rfl
  intro k _
  rw [dvec_ne _ hb0, map_one, mul_one]
  by_cases ha : a = 0
  · subst ha; simp [dvec_zero]
  · simp [dvec_ne _ ha, ha]

/-- Restriction of `φ` (commuting with `σ`) to the fixed subfield. -/
@[expose] def restrictFix {F : Type*} [Field F] {σ : F ≃+* F} (φ : F ≃+* F)
    (hφ : ∀ x, φ (σ x) = σ (φ x)) : fixSub σ ≃+* fixSub σ where
  toFun x := ⟨φ x, by rw [mem_fixSub, ← hφ, (mem_fixSub.mp x.2)]⟩
  invFun x := ⟨φ.symm x, by
    rw [mem_fixSub]
    apply φ.injective
    rw [hφ, RingEquiv.apply_symm_apply, (mem_fixSub.mp x.2)]⟩
  left_inv x := Subtype.ext (φ.symm_apply_apply _)
  right_inv x := Subtype.ext (φ.apply_symm_apply _)
  map_mul' x y := Subtype.ext (map_mul φ _ _)
  map_add' x y := Subtype.ext (map_add φ _ _)

theorem restrictFix_coe {F : Type*} [Field F] {σ : F ≃+* F} (φ : F ≃+* F)
    (hφ : ∀ x, φ (σ x) = σ (φ x)) (x : fixSub σ) : ((restrictFix φ hφ x : fixSub σ) : F) = φ x :=
  rfl

/-- Diagonal scalars: `sur_classes` over the fixed subfield (the trace-zero line is `ω · Fix σ`). -/
theorem diag_lam : ∃ K₀ L₁ : ℕ, ∀ (F : Type) [Field F] [Finite F] (σ : F ≃+* F),
    IsUnitaryInvolution σ → K₀ < Nat.card F → ∀ (m : ℕ) (u : Fin (2 * L₁) → Fˣ)
    (φ : Fin (2 * L₁) → (F ≃+* F)), (∀ k x, φ k (σ x) = σ (φ k x)) →
    ∃ lam : Fin (2 * L₁) → F, (∀ k, σ (lam k) = lam k ∧ lam k ≠ 0) ∧
      ∀ a : Fin (m + 1), ∀ z : F, σ z = - z → ∃ t : Fin (2 * L₁) → F, (∀ k, σ (t k) = - t k) ∧
        z = ∑ k, ((dvec (u k : F) : Fin (m + 1) → F) a * σ ((dvec (u k : F) : Fin (m + 1) → F) a) *
          lam k ^ 2 * φ k (t k) - t k) := by
  obtain ⟨K₁, L₁, h⟩ := sur_classes 2 2
  refine ⟨K₁ ^ 2, L₁, fun F _ _ σ hσ hK m u φ hφ => ?_⟩
  have hF := natCard_eq_sq hσ
  have hKb : K₁ < Nat.card (fixSub σ) := by
    by_contra hle
    rw [not_lt] at hle
    have : Nat.card F ≤ K₁ ^ 2 := by rw [hF]; exact Nat.pow_le_pow_left hle 2
    omega
  obtain ⟨ω, hω0, hω⟩ := hσ.exists_traceZero
  have hσω : σ ω = - ω := by linear_combination hω
  have hκ : ∀ k, σ (φ k ω / ω) = φ k ω / ω := fun k => by
    rw [map_div₀, ← hφ, hσω, map_neg, neg_div_neg_eq]
  have hκ0 : ∀ k, φ k ω / ω ≠ 0 := fun k =>
    div_ne_zero ((map_ne_zero (φ k)).mpr hω0) hω0
  have hN : ∀ k, σ ((u k : F) * σ (u k : F)) = (u k : F) * σ (u k : F) := fun k => by
    rw [map_mul, hσ.invol, mul_comm]
  let μ' : Fin (2 * L₁) → Fin 2 → fixSub σ := fun k b =>
    ⟨(if b = 0 then 1 else (u k : F) * σ (u k : F)) * (φ k ω / ω), by
      rw [mem_fixSub, map_mul, hκ]
      congr 1
      split_ifs
      · simp
      · exact hN k⟩
  have hμ' : ∀ k b, μ' k b ≠ 0 := by
    intro k b h0
    have h1 := congrArg Subtype.val h0
    simp only [μ', ZeroMemClass.coe_zero] at h1
    rcases mul_eq_zero.mp h1 with h2 | h2
    · split_ifs at h2
      · exact one_ne_zero h2
      · exact mul_ne_zero (Units.ne_zero _) ((map_ne_zero σ).mpr (Units.ne_zero _)) h2
    · exact hκ0 k h2
  obtain ⟨lam', hlam', hsol⟩ := h (fixSub σ) hKb (fun k => restrictFix (φ k) (hφ k)) μ' hμ'
    (fun _ _ => 2) (fun _ _ => by norm_num)
  refine ⟨fun k => (lam' k : F), fun k => ⟨mem_fixSub.mp (lam' k).2, fun h0 => hlam' k (Subtype.ext h0)⟩,
    fun a z hz => ?_⟩
  have hs : σ (z / ω) = z / ω := by rw [map_div₀, hz, hσω, neg_div_neg_eq]
  obtain ⟨t', ht'⟩ := hsol (if a = 0 then 1 else 0) ⟨z / ω, mem_fixSub.mpr hs⟩
  refine ⟨fun k => ω * (t' k : F), fun k => ?_, ?_⟩
  · rw [map_mul, hσω, mem_fixSub.mp (t' k).2]; ring
  · have hz' : z = ω * (z / ω) := by field_simp
    have h2 := congrArg (fixSub σ).subtype ht'
    rw [map_sum] at h2
    simp only [map_sub, map_mul, map_pow, zpow_ofNat, Subfield.subtype_apply, μ']
      at h2
    simp only [restrictFix_coe] at h2
    rw [hz', h2, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    have hφω : φ k ω = (φ k ω / ω) * ω := by field_simp
    rw [map_mul, hφω]
    by_cases ha : a = 0
    · subst ha; simp [dvec_zero]; field_simp
    · simp [dvec_ne _ ha, ha]; field_simp

end NikolovSegal.Quasisimple.LargeField.U
