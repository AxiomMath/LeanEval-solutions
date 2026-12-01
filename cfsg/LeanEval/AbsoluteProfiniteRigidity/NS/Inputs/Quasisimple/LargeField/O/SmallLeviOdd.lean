module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.O.SmallLeviOmega

/-!
# Small Levi lemma, odd case: the reduced identity (node `qs-o-smalllevi`)
-/

public section

namespace NikolovSegal.Quasisimple.LargeField.O

open Matrix NikolovSegal.Quasisimple.Width.Om

variable {K : Type} [Field K] {m : ℕ}

theorem oslv_odd_id (s : K) (hs : s ≠ 0) :
    oslvXr (1 : Matrix Unit Unit K) (fun _ => -s) ∘
    oslvYr (1 : Matrix Unit Unit K) (fun _ => -s⁻¹) ∘
    oslvXr (1 : Matrix Unit Unit K) (fun _ => 1 - s) ∘
    oslvYr (1 : Matrix Unit Unit K) (fun _ => 1) ∘
    oslvXr (1 : Matrix Unit Unit K) (fun _ => 1) =
      oslvLev (s ^ 2) (1 : Matrix Unit Unit K) := by
  funext ⟨ξ, z, η⟩
  have hz : z = fun _ => z () := by funext u; rfl
  rw [hz]
  simp only [Function.comp, oslvXr, oslvYr, oslvLev, oslvB, oslvQ]
  ext
  · simp [Matrix.mulVec, dotProduct]
    field_simp
    ring
  ·
    simp [Matrix.mulVec, dotProduct]
    field_simp
    ring
  · simp [Matrix.mulVec, dotProduct]
    field_simp
    ring

theorem oslv_odd_det (h2 : (2 : K) ≠ 0) : ((1 : Matrix Unit Unit K) + (1 : Matrix Unit Unit K)ᵀ).det ≠ 0 := by
  rw [Matrix.det_unique]
  simp only [Matrix.add_apply, Matrix.one_apply_eq, Matrix.transpose_apply]
  rwa [one_add_one_eq_two]

/-- Reduced reflections for the odd case: `h(δ) = r_{e-f} r_{e-δf}`. -/
theorem oslv_odd_refl2 (δ : K) (hδ : δ ≠ 0) :
    oslvReflComp (1 : Matrix Unit Unit K) [((1 : K), (fun _ => 0 : Unit → K), (-1 : K)),
      ((1 : K), (fun _ => 0 : Unit → K), -δ)] = oslvLev δ (1 : Matrix Unit Unit K) := by
  funext ⟨ξ, z, η⟩
  have hz : z = fun _ => z () := by funext u; rfl
  rw [hz]
  simp only [oslvReflComp, Function.comp, oslvRefl, oslvLev, oslvNq, oslvB, oslvQ, id]
  ext
  · simp [Matrix.mulVec, dotProduct]
    field_simp
    ring
  · simp [Matrix.mulVec, dotProduct]
  · simp [Matrix.mulVec, dotProduct]
    field_simp
    ring

/-- Reduced reflections for the odd case: `h(δ) · (-1) = r_{e-f} r_{e-δf} r_{z}`. -/
theorem oslv_odd_refl3 (δ : K) (hδ : δ ≠ 0) :
    oslvReflComp (1 : Matrix Unit Unit K) [((1 : K), (fun _ => 0 : Unit → K), (-1 : K)),
      ((1 : K), (fun _ => 0 : Unit → K), -δ), ((0 : K), (fun _ => 1 : Unit → K), (0 : K))] =
      oslvLev δ (-1 : Matrix Unit Unit K) := by
  funext ⟨ξ, z, η⟩
  have hz : z = fun _ => z () := by funext u; rfl
  rw [hz]
  simp only [oslvReflComp, Function.comp, oslvRefl, oslvLev, oslvNq, oslvB, oslvQ, id]
  ext
  · simp [Matrix.mulVec, dotProduct]
    field_simp
    ring
  · simp [Matrix.mulVec, dotProduct]
    ring
  · simp [Matrix.mulVec, dotProduct]
    field_simp
    ring

theorem oslv_odd_iso {H : Matrix Unit Unit K}
    (hH : ∀ z, oslvQ (1 : Matrix Unit Unit K) (H *ᵥ z) = oslvQ (1 : Matrix Unit Unit K) z) :
    H = 1 ∨ H = -1 := by
  have h := hH (fun _ => 1)
  simp only [oslvQ, Matrix.mulVec, dotProduct, Finset.univ_unique, Finset.sum_singleton,
    Matrix.one_apply_eq, mul_one] at h
  have h' : (H default default - 1) * (H default default + 1) = 0 := by linear_combination h
  have hHe : H = Matrix.of fun _ _ => H default default := by
    ext i j; simp [Subsingleton.elim i default, Subsingleton.elim j default]
  rcases mul_eq_zero.1 h' with h1 | h1
  · left
    rw [hHe]; ext i j
    simp [Matrix.one_apply, Subsingleton.elim i j, sub_eq_zero.1 h1]
  · right
    rw [hHe]; ext i j
    simp [Matrix.one_apply, Subsingleton.elim i j, eq_neg_of_add_eq_zero_left h1]

theorem oslv_odd_core [Finite K] (h2 : (2 : K) ≠ 0) (j₀ : Fin m)
    {L : GL (OI m Unit) K} (hL : L ∈ OmG m (1 : Matrix Unit Unit K)) {δ : K} (hδ : δ ≠ 0)
    {H : Matrix Unit Unit K}
    (hH : ∀ z, oslvQ (1 : Matrix Unit Unit K) (H *ᵥ z) = oslvQ (1 : Matrix Unit Unit K) z)
    (hLw : ∀ v, (L : Matrix (OI m Unit) (OI m Unit) K) *ᵥ v = oslvLift j₀ (oslvLev δ H) v) :
    ∃ u₁ ∈ Rp m (1 : Matrix Unit Unit K), ∃ u₂ ∈ Rm m (1 : Matrix Unit Unit K),
      ∃ u₃ ∈ Rp m (1 : Matrix Unit Unit K), ∃ u₄ ∈ Rm m (1 : Matrix Unit Unit K),
      ∃ u₅ ∈ Rp m (1 : Matrix Unit Unit K), L = u₁ * u₂ * u₃ * u₄ * u₅ := by
  have hnd := oslv_odd_det h2
  have h2' : (-1 : K) ≠ 0 := neg_ne_zero.2 one_ne_zero
  rcases oslv_odd_iso hH with rfl | rfl
  · have := (oslv_OmG_odd (1 : Matrix Unit Unit K) j₀ h2 hnd hL
      [((1 : K), (fun _ => 0 : Unit → K), (-1 : K)), ((1 : K), (fun _ => 0 : Unit → K), -δ)]
      (by
        intro t ht
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl <;> simp [oslvNq, oslvQ, hδ])
      (by rw [oslv_odd_refl2 δ hδ]; exact hLw)).2
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, oslvNq,
      oslvQ] at this
    obtain ⟨s, hs⟩ := this
    simp [Matrix.mulVec, dotProduct] at hs
    have hs0 : s ≠ 0 := by
      rintro rfl; apply hδ; simpa using hs
    have hδs : δ = s ^ 2 := by rw [pow_two]; linear_combination hs
    refine oslv_five (1 : Matrix Unit Unit K) j₀ δ 1 hLw (fun _ => -s) (fun _ => -s⁻¹)
      (fun _ => 1 - s) (fun _ => 1) (fun _ => 1) ?_
    rw [hδs]; exact oslv_odd_id s hs0
  · exfalso
    have := (oslv_OmG_odd (1 : Matrix Unit Unit K) j₀ h2 hnd hL
      [((1 : K), (fun _ => 0 : Unit → K), (-1 : K)), ((1 : K), (fun _ => 0 : Unit → K), -δ),
        ((0 : K), (fun _ => 1 : Unit → K), (0 : K))]
      (by
        intro t ht
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl | rfl <;> simp [oslvNq, oslvQ, hδ])
      (by rw [oslv_odd_refl3 δ hδ]; exact hLw)).1
    simp only [List.length_cons, List.length_nil, zero_add, Nat.reduceAdd] at this
    have h3 : (-1 : Kˣ) ^ 3 = -1 := by norm_num
    rw [h3] at this
    apply h2
    have := congrArg Units.val this
    simp at this
    linear_combination -this

end NikolovSegal.Quasisimple.LargeField.O
