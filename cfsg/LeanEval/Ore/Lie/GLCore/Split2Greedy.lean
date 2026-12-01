module

public import LeanEval.Ore.Lie.GLCore.Split2Count
public import LeanEval.Ore.Lie.GLCore.Split2Step
public import LeanEval.Ore.Lie.GLCore.Split2Dim

/-!
# split_two: the greedy extension step with counting
-/

public section

namespace CFSG.LeanEval.Ore.GLCore

open Matrix Module

variable {K : Type*} [Field K]

theorem natCard_vec [Finite K] (hK : Nat.card K = 2) (N : ℕ) : Nat.card (Fin N → K) = 2 ^ N := by
  rw [Nat.card_fun, hK, Nat.card_eq_fintype_card, Fintype.card_fin]

theorem s2_finrank_sup_le' {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (p q : Submodule K V) : finrank K ↥(p ⊔ q) ≤ finrank K p + finrank K q := by
  have := Submodule.finrank_sup_add_finrank_inf_eq p q
  omega

theorem extend_step [Finite K] (hK : Nat.card K = 2) {N : ℕ} (A Ai : Matrix (Fin N) (Fin N) K)
    (hAi : Ai * A = 1) (W : Submodule K (Fin N → K)) (hW : Disjoint W (W.map (Tl A)))
    (c0 : Fin N → K) (hc0 : c0 ∉ W.map (Tl A)) (w κ : ℕ) (hw : finrank K W ≤ w)
    (hκ : finrank K (LinearMap.ker (Tl A)) ≤ κ) (P : Set (Fin N → K)) (p : ℕ)
    (hP : P.ncard ≤ p) (hlt : 2 * 2 ^ (2 * w) + 2 ^ (κ + 2 * w) + 2 ^ (κ + w) + p < 2 ^ N) :
    ∃ x, x ∉ P ∧ x ∉ W ⊔ W.map (Tl A) ∧
      Disjoint (W ⊔ Submodule.span K {x}) ((W ⊔ Submodule.span K {x}).map (Tl A)) ∧
      c0 ∉ (W ⊔ Submodule.span K {x}).map (Tl A) := by
  classical
  set Y := W ⊔ W.map (Tl A) with hY
  set Z := W.map (Tl A) with hZ
  have hZw : finrank K Z ≤ w := (Submodule.finrank_map_le _ _).trans hw
  have hYw : finrank K Y ≤ 2 * w := by
    have h := s2_finrank_sup_le' W Z
    have e : finrank K Y = finrank K ↥(W ⊔ Z) := rfl
    omega
  let AL : (Fin N → K) →ₗ[K] (Fin N → K) := Matrix.mulVecLin A
  have hAker : finrank K (LinearMap.ker AL) = 0 := by
    have : LinearMap.ker AL = ⊥ := by
      rw [LinearMap.ker_eq_bot']
      intro v hv
      have : Ai *ᵥ (A *ᵥ v) = 0 := by
        have h : A *ᵥ v = 0 := hv
        rw [h, Matrix.mulVec_zero]
      rwa [Matrix.mulVec_mulVec, hAi, Matrix.one_mulVec] at this
    rw [this]; simp
  let S : Fin 5 → Set (Fin N → K) := ![(Y : Set _), {x | A *ᵥ x ∈ Y}, {x | Tl A x ∈ Y ∧ Tl A x ∉ Z},
    {x | Tl A x - c0 ∈ Z}, P]
  have hbd : ∑ i, (S i).ncard < Nat.card (Fin N → K) := by
    rw [natCard_vec hK]
    have b0 : (S 0).ncard ≤ 2 ^ (2 * w) :=
      (affLE_submodule Y hYw).ncard_le hK
    have b1 : (S 1).ncard ≤ 2 ^ (2 * w) := by
      have h := finrank_comap_le AL Y
      have : AffLE (K := K) (S 1) (2 * w) :=
        (affLE_submodule (Y.comap AL) (by omega)).subset (fun x hx => hx)
      exact this.ncard_le hK
    have b2 : (S 2).ncard ≤ 2 ^ (κ + 2 * w) := by
      have h := finrank_comap_le (Tl A) Y
      have : AffLE (K := K) (S 2) (κ + 2 * w) :=
        (affLE_submodule (Y.comap (Tl A)) (by omega)).subset (fun x hx => hx.1)
      exact this.ncard_le hK
    have b3 : (S 3).ncard ≤ 2 ^ (κ + w) := by
      by_cases hne : (S 3).Nonempty
      · obtain ⟨x₀, hx₀⟩ := hne
        have h := finrank_comap_le (Tl A) Z
        have : AffLE (K := K) (S 3) (κ + w) := by
          refine ⟨x₀, Z.comap (Tl A), by omega, fun s hs => ?_⟩
          show Tl A (s - x₀) ∈ Z
          rw [map_sub]
          have h1 : Tl A s - c0 ∈ Z := hs
          have h2 : Tl A x₀ - c0 ∈ Z := hx₀
          have := Z.sub_mem h1 h2
          simpa using this
        exact this.ncard_le hK
      · rw [Set.not_nonempty_iff_eq_empty.mp hne]
        simp
    have b4 : (S 4).ncard ≤ p := hP
    rw [Fin.sum_univ_five]
    simp only [S] at b0 b1 b2 b3 b4 ⊢
    omega
  obtain ⟨x, hx⟩ := exists_not_mem_of_sum_lt S hbd
  have x0 : x ∉ Y := hx 0
  have x1 : A *ᵥ x ∉ Y := fun h => hx 1 h
  have x2 : Tl A x ∈ Y → Tl A x ∈ Z := fun h => by
    by_contra hz; exact hx 2 ⟨h, hz⟩
  have x3 : Tl A x - c0 ∉ Z := fun h => hx 3 h
  have x4' : x ∉ P := hx 4
  refine ⟨x, x4', x0, ?_, ?_⟩
  · exact step_disjoint hK A W x hW x0 x1 x2
  · rw [Submodule.map_sup, Submodule.map_span, Set.image_singleton]
    intro hmem
    obtain ⟨τ, hτ, y, hy, hsum⟩ := Submodule.mem_sup.mp hmem
    obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hy
    rcases card_two_cases hK b with rfl | rfl
    · simp only [zero_smul, add_zero] at hsum
      exact hc0 (hsum ▸ hτ)
    · apply x3
      simp only [one_smul] at hsum
      have : Tl A x - c0 = -τ := by rw [← hsum]; abel
      rw [this]; exact Z.neg_mem hτ

end CFSG.LeanEval.Ore.GLCore
