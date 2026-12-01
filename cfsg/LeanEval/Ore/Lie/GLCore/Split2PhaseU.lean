module

public import LeanEval.Ore.Lie.GLCore.Split2Greedy
public import LeanEval.Ore.Lie.GLCore.Split2Data

/-!
# split_two: choice of `U = ⟨u₁, u₂⟩` by counting (type α: `U ∩ (W + T W) = 0`)
-/

public section

namespace CFSG.LeanEval.Ore.GLCore

open Matrix Module

variable {K : Type*} [Field K]

theorem finrank_ker_M_le {N : ℕ} (A Ai : Matrix (Fin N) (Fin N) K) (hA : A * Ai = 1) :
    finrank K (LinearMap.ker (Matrix.mulVecLin (Ai - 1))) ≤ finrank K (LinearMap.ker (Tl A)) := by
  apply Submodule.finrank_mono
  intro v hv
  rw [LinearMap.mem_ker] at hv ⊢
  have h : (Ai - 1) *ᵥ v = 0 := hv
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at h
  show (A - 1) *ᵥ v = 0
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero]
  calc A *ᵥ v = A *ᵥ (Ai *ᵥ v) := by rw [h]
    _ = v := by rw [Matrix.mulVec_mulVec, hA, Matrix.one_mulVec]

theorem exists_U [Finite K] (hK : Nat.card K = 2) {N : ℕ} (A Ai : Matrix (Fin N) (Fin N) K)
    (hA : A * Ai = 1) (W : Submodule K (Fin N → K)) (c0 : Fin N → K) (w κ : ℕ)
    (hw : finrank K W ≤ w) (hκ : finrank K (LinearMap.ker (Tl A)) ≤ κ)
    (hlt : 2 * (2 ^ (2 * w) + 2 ^ (w + κ) + 2 ^ w) < 2 ^ N) :
    ∃ u₁ u₂ : Fin N → K, GoodU A Ai c0 W u₁ ∧ GoodU A Ai c0 W u₂ ∧ GoodU A Ai c0 W (u₁ + u₂) := by
  classical
  set Z := W.map (Tl A) with hZ
  have hZw : finrank K Z ≤ w := (Submodule.finrank_map_le _ _).trans hw
  have hYw : finrank K ↥(W ⊔ Z) ≤ 2 * w := by
    have h := s2_finrank_sup_le' W Z
    omega
  let Ml : (Fin N → K) →ₗ[K] (Fin N → K) := Matrix.mulVecLin (Ai - 1)
  have hMk : finrank K (LinearMap.ker Ml) ≤ finrank K (LinearMap.ker (Tl A)) :=
    finrank_ker_M_le A Ai hA
  let Bad : Set (Fin N → K) :=
    (↑(W ⊔ Z) : Set _) ∪ {u | Ml u ∈ W} ∪ {u | ∃ τ ∈ Z, u = c0 + τ}
  have hcard : 2 * Bad.ncard < Nat.card (Fin N → K) := by
    rw [natCard_vec hK]
    have b1 : (↑(W ⊔ Z) : Set (Fin N → K)).ncard ≤ 2 ^ (2 * w) :=
      (affLE_submodule (W ⊔ Z) hYw).ncard_le hK
    have b2 : ({u | Ml u ∈ W} : Set (Fin N → K)).ncard ≤ 2 ^ (w + κ) := by
      have h := finrank_comap_le Ml W
      have : AffLE (K := K) ({u | Ml u ∈ W} : Set (Fin N → K)) (w + κ) :=
        (affLE_submodule (W.comap Ml) (by omega)).subset (fun x hx => hx)
      exact this.ncard_le hK
    have b3 : ({u | ∃ τ ∈ Z, u = c0 + τ} : Set (Fin N → K)).ncard ≤ 2 ^ w := by
      have : AffLE (K := K) ({u | ∃ τ ∈ Z, u = c0 + τ} : Set (Fin N → K)) w := by
        refine ⟨c0, Z, hZw, ?_⟩
        rintro s ⟨τ, hτ, rfl⟩
        simpa using hτ
      exact this.ncard_le hK
    have hu : Bad.ncard ≤ (↑(W ⊔ Z) : Set (Fin N → K)).ncard + ({u | Ml u ∈ W} : Set (Fin N → K)).ncard
        + ({u | ∃ τ ∈ Z, u = c0 + τ} : Set (Fin N → K)).ncard := by
      refine (Set.ncard_union_le _ _).trans ?_
      have := Set.ncard_union_le (↑(W ⊔ Z) : Set (Fin N → K)) {u | Ml u ∈ W}
      omega
    omega
  obtain ⟨u₁, u₂, h1, h2, h3⟩ := exists_pair_avoid Bad hcard
  have good : ∀ u, u ∉ Bad → GoodU A Ai c0 W u := by
    intro u hu
    refine ⟨fun h => hu (Or.inl (Or.inl h)), fun h => hu (Or.inl (Or.inr h)), ?_⟩
    intro τ hτ hh
    exact hu (Or.inr ⟨τ, hτ, hh⟩)
  exact ⟨u₁, u₂, good _ h1, good _ h2, good _ h3⟩

theorem exists_U' [Finite K] (hK : Nat.card K = 2) {N : ℕ} (A Ai : Matrix (Fin N) (Fin N) K)
    (W : Submodule K (Fin N → K)) (c0 : Fin N → K) (dY dG dZ p : ℕ)
    (hY : finrank K ↥(W ⊔ W.map (Tl A)) ≤ dY)
    (hG : finrank K ↥(W.comap (Matrix.mulVecLin (Ai - 1))) ≤ dG)
    (hZ : finrank K ↥(W.map (Tl A)) ≤ dZ) (P : Set (Fin N → K)) (hP : P.ncard ≤ p)
    (hlt : 2 * (2 ^ dY + 2 ^ dG + 2 ^ dZ + p) < 2 ^ N) :
    ∃ u₁ u₂ : Fin N → K, GoodU A Ai c0 W u₁ ∧ GoodU A Ai c0 W u₂ ∧ GoodU A Ai c0 W (u₁ + u₂) ∧
      u₁ ∉ P ∧ u₂ ∉ P ∧ u₁ + u₂ ∉ P := by
  classical
  set Z := W.map (Tl A) with hZdef
  let Ml : (Fin N → K) →ₗ[K] (Fin N → K) := Matrix.mulVecLin (Ai - 1)
  let Bad : Set (Fin N → K) :=
    (↑(W ⊔ Z) : Set _) ∪ {u | Ml u ∈ W} ∪ {u | ∃ τ ∈ Z, u = c0 + τ} ∪ P
  have hcard : 2 * Bad.ncard < Nat.card (Fin N → K) := by
    rw [natCard_vec hK]
    have b1 : (↑(W ⊔ Z) : Set (Fin N → K)).ncard ≤ 2 ^ dY := (affLE_submodule (W ⊔ Z) hY).ncard_le hK
    have b2 : ({u | Ml u ∈ W} : Set (Fin N → K)).ncard ≤ 2 ^ dG := by
      have : AffLE (K := K) ({u | Ml u ∈ W} : Set (Fin N → K)) dG :=
        (affLE_submodule (W.comap Ml) hG).subset (fun x hx => hx)
      exact this.ncard_le hK
    have b3 : ({u | ∃ τ ∈ Z, u = c0 + τ} : Set (Fin N → K)).ncard ≤ 2 ^ dZ := by
      have : AffLE (K := K) ({u | ∃ τ ∈ Z, u = c0 + τ} : Set (Fin N → K)) dZ := by
        refine ⟨c0, Z, hZ, ?_⟩
        rintro s ⟨τ, hτ, rfl⟩
        simpa using hτ
      exact this.ncard_le hK
    have hu : Bad.ncard ≤ (↑(W ⊔ Z) : Set (Fin N → K)).ncard +
        ({u | Ml u ∈ W} : Set (Fin N → K)).ncard +
        ({u | ∃ τ ∈ Z, u = c0 + τ} : Set (Fin N → K)).ncard + P.ncard := by
      refine (Set.ncard_union_le _ _).trans ?_
      have h1 := Set.ncard_union_le (↑(W ⊔ Z) : Set (Fin N → K)) {u | Ml u ∈ W}
      have h2 := Set.ncard_union_le ((↑(W ⊔ Z) : Set (Fin N → K)) ∪ {u | Ml u ∈ W})
        {u | ∃ τ ∈ Z, u = c0 + τ}
      omega
    omega
  obtain ⟨u₁, u₂, h1, h2, h3⟩ := exists_pair_avoid Bad hcard
  have good : ∀ u, u ∉ Bad → GoodU A Ai c0 W u := by
    intro u hu
    refine ⟨fun h => hu (Or.inl (Or.inl (Or.inl h))), fun h => hu (Or.inl (Or.inl (Or.inr h))), ?_⟩
    intro τ hτ hh
    exact hu (Or.inl (Or.inr ⟨τ, hτ, hh⟩))
  exact ⟨u₁, u₂, good _ h1, good _ h2, good _ h3, fun h => h1 (Or.inr h), fun h => h2 (Or.inr h),
    fun h => h3 (Or.inr h)⟩

end CFSG.LeanEval.Ore.GLCore
