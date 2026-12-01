module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.O.SmallLeviOmega

/-!
# Small Levi lemma, plus type: the reduced identity (node `qs-o-smalllevi`)
-/

public section

namespace NikolovSegal.Quasisimple.LargeField.O

open Matrix NikolovSegal.Quasisimple.Width.Om

variable {K : Type} [Field K] {m : ℕ}

/-- The model matrix `M₀` of the plus type. -/
@[expose] def oslvMP (K : Type) [Field K] : Matrix (Fin 2) (Fin 2) K := !![0, 1; 0, 0]

theorem oslv_plus_id (s₀ s₁ : K) (h₀ : s₀ ≠ 0) (h₁ : s₁ ≠ 0) :
    oslvXr (oslvMP K) ![-s₀, -s₁] ∘
    oslvYr (oslvMP K) ![-s₁⁻¹, -s₀⁻¹] ∘
    oslvXr (oslvMP K) ![1 - s₀, 1 - s₁] ∘
    oslvYr (oslvMP K) ![1, 1] ∘
    oslvXr (oslvMP K) ![1, 1] =
      oslvLev (s₀ * s₁) !![s₀ / s₁, 0; 0, s₁ / s₀] := by
  funext ⟨ξ, z, η⟩
  have hz : z = ![z 0, z 1] := by funext u; fin_cases u <;> rfl
  rw [hz]
  simp only [Function.comp, oslvXr, oslvYr, oslvLev, oslvB, oslvQ, oslvMP]
  ext i
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.vecHead, Matrix.vecTail]
    field_simp
    ring
  · fin_cases i
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.vecHead, Matrix.vecTail]
      field_simp
      ring
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.vecHead, Matrix.vecTail]
      field_simp
      ring
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.vecHead, Matrix.vecTail]
    field_simp
    ring

theorem oslv_plus_Q (z : Fin 2 → K) : oslvQ (oslvMP K) z = z 0 * z 1 := by
  simp [oslvQ, oslvMP, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.vecHead,
    Matrix.vecTail]

theorem oslv_plus_iso {H : Matrix (Fin 2) (Fin 2) K}
    (hH : ∀ z, oslvQ (oslvMP K) (H *ᵥ z) = oslvQ (oslvMP K) z) :
    (∃ μ : K, μ ≠ 0 ∧ H = !![μ, 0; 0, μ⁻¹]) ∨ (∃ a : K, a ≠ 0 ∧ H = !![0, a; a⁻¹, 0]) := by
  have h0 := hH ![1, 0]
  have h1 := hH ![0, 1]
  have h2 := hH ![1, 1]
  simp only [oslv_plus_Q, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.head_cons] at h0 h1 h2
  simp only [mul_one, mul_zero, add_zero, zero_add] at h0 h1 h2
  by_cases h10 : H 1 0 = 0
  · left
    have h00 : H 0 0 * H 1 1 = 1 := by
      rw [h10] at h2; linear_combination h2 - h1
    have h00' : H 0 0 ≠ 0 := left_ne_zero_of_mul_eq_one h00
    have h11' : H 1 1 ≠ 0 := right_ne_zero_of_mul_eq_one h00
    have h01 : H 0 1 = 0 := by
      rcases mul_eq_zero.1 h1 with h | h
      · exact h
      · exact absurd h h11'
    refine ⟨H 0 0, h00', ?_⟩
    have : H 1 1 = (H 0 0)⁻¹ := eq_inv_of_mul_eq_one_right h00
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h01, h10, this]
  · right
    have h00 : H 0 0 = 0 := by
      rcases mul_eq_zero.1 h0 with h | h
      · exact h
      · exact absurd h h10
    have h01h10 : H 0 1 * H 1 0 = 1 := by
      rw [h00] at h2; linear_combination h2 - h1
    have h01 : H 0 1 ≠ 0 := left_ne_zero_of_mul_eq_one h01h10
    have h11 : H 1 1 = 0 := by
      rcases mul_eq_zero.1 h1 with h | h
      · exact absurd h h01
      · exact h
    refine ⟨H 0 1, h01, ?_⟩
    have : H 1 0 = (H 0 1)⁻¹ := eq_inv_of_mul_eq_one_right h01h10
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h00, h11, this]

theorem oslv_plus_det : ((oslvMP K) + (oslvMP K)ᵀ).det ≠ 0 := by
  simp [oslvMP, Matrix.det_fin_two]

theorem oslv_plus_refl4 (δ μ : K) (hδ : δ ≠ 0) (hμ : μ ≠ 0) :
    oslvReflComp (oslvMP K) [((1 : K), (fun _ => 0 : Fin 2 → K), (-1 : K)),
      ((1 : K), (fun _ => 0 : Fin 2 → K), -δ), ((0 : K), ![1, 1], (0 : K)),
      ((0 : K), ![1, μ], (0 : K))] = oslvLev δ !![μ, 0; 0, μ⁻¹] := by
  funext ⟨ξ, z, η⟩
  have hz : z = ![z 0, z 1] := by funext u; fin_cases u <;> rfl
  rw [hz]
  simp only [oslvReflComp, Function.comp, oslvRefl, oslvLev, oslvNq, oslvB, oslvQ, oslvMP, id]
  ext i
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.vecHead, Matrix.vecTail]
    field_simp
    ring
  · fin_cases i
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.vecHead, Matrix.vecTail]
      field_simp
      ring
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.vecHead, Matrix.vecTail]
      field_simp
      ring
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.vecHead, Matrix.vecTail]
    field_simp
    ring

theorem oslv_plus_refl5 (δ a : K) (hδ : δ ≠ 0) (ha : a ≠ 0) :
    oslvReflComp (oslvMP K) [((1 : K), (fun _ => 0 : Fin 2 → K), (-1 : K)),
      ((1 : K), (fun _ => 0 : Fin 2 → K), -δ), ((0 : K), ![1, 1], (0 : K)),
      ((0 : K), ![1, a], (0 : K)), ((0 : K), ![1, -1], (0 : K))] =
      oslvLev δ !![0, a; a⁻¹, 0] := by
  funext ⟨ξ, z, η⟩
  have hz : z = ![z 0, z 1] := by funext u; fin_cases u <;> rfl
  rw [hz]
  simp only [oslvReflComp, Function.comp, oslvRefl, oslvLev, oslvNq, oslvB, oslvQ, oslvMP, id]
  ext i
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.vecHead, Matrix.vecTail]
    field_simp
    ring
  · fin_cases i
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.vecHead, Matrix.vecTail]
      field_simp
      ring
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.vecHead, Matrix.vecTail]
      field_simp
      ring
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.vecHead, Matrix.vecTail]
    field_simp
    ring

theorem oslv_plus_core [Finite K] (j₀ : Fin m)
    {L : GL (OI m (Fin 2)) K} (hL : L ∈ OmG m (oslvMP K)) {δ : K} (hδ : δ ≠ 0)
    {H : Matrix (Fin 2) (Fin 2) K}
    (hH : ∀ z, oslvQ (oslvMP K) (H *ᵥ z) = oslvQ (oslvMP K) z)
    (hLw : ∀ v, (L : Matrix (OI m (Fin 2)) (OI m (Fin 2)) K) *ᵥ v =
      oslvLift j₀ (oslvLev δ H) v) :
    ∃ u₁ ∈ Rp m (oslvMP K), ∃ u₂ ∈ Rm m (oslvMP K), ∃ u₃ ∈ Rp m (oslvMP K),
      ∃ u₄ ∈ Rm m (oslvMP K), ∃ u₅ ∈ Rp m (oslvMP K), L = u₁ * u₂ * u₃ * u₄ * u₅ := by
  have hnd := oslv_plus_det (K := K)
  rcases oslv_plus_iso hH with ⟨μ, hμ, rfl⟩ | ⟨a, ha, rfl⟩
  · have := (oslv_OmG_both (oslvMP K) j₀ hnd hL
      [((1 : K), (fun _ => 0 : Fin 2 → K), (-1 : K)), ((1 : K), (fun _ => 0 : Fin 2 → K), -δ),
        ((0 : K), ![1, 1], (0 : K)), ((0 : K), ![1, μ], (0 : K))]
      (by
        intro t ht
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl | rfl | rfl <;>
          simp [oslvNq, oslv_plus_Q, hδ, hμ])
      (by rw [oslv_plus_refl4 δ μ hδ hμ]; exact hLw)).2
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, oslvNq,
      oslv_plus_Q] at this
    obtain ⟨s₀, hs⟩ := this
    simp at hs
    have hs0 : s₀ ≠ 0 := by
      rintro rfl; simp at hs; tauto
    have h1 : s₀ * (s₀ / μ) = δ := by
      field_simp; linear_combination -hs
    refine oslv_five (oslvMP K) j₀ δ _ hLw ![-s₀, -(s₀ / μ)] ![-(s₀ / μ)⁻¹, -s₀⁻¹]
      ![1 - s₀, 1 - s₀ / μ] ![1, 1] ![1, 1] ?_
    have hid := oslv_plus_id s₀ (s₀ / μ) hs0 (div_ne_zero hs0 hμ)
    rw [hid, h1]
    congr 1
    have e1 : s₀ / (s₀ / μ) = μ := by field_simp
    have e2 : s₀ / μ / s₀ = μ⁻¹ := by field_simp
    rw [e1, e2]
  · exfalso
    have := (oslv_OmG_both (oslvMP K) j₀ hnd hL
      [((1 : K), (fun _ => 0 : Fin 2 → K), (-1 : K)), ((1 : K), (fun _ => 0 : Fin 2 → K), -δ),
        ((0 : K), ![1, 1], (0 : K)), ((0 : K), ![1, a], (0 : K)), ((0 : K), ![1, -1], (0 : K))]
      (by
        intro t ht
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl | rfl | rfl | rfl <;>
          simp [oslvNq, oslv_plus_Q, hδ, ha])
      (by rw [oslv_plus_refl5 δ a hδ ha]; exact hLw)).1
    simp at this
    exact absurd this (by decide)

end NikolovSegal.Quasisimple.LargeField.O
