module

public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.GroupTheory.OrderOfElement

/-!
# split_two: the greedy step `W ↦ W + ⟨x⟩` preserving `W ∩ T W = 0`
-/

public section

namespace CFSG.LeanEval.Ore.GLCore

open Matrix

variable {K : Type*} [Field K]

theorem card_two_char [Finite K] (hK : Nat.card K = 2) : (2 : K) = 0 := by
  haveI := Fintype.ofFinite K
  have := Nat.cast_card_eq_zero K
  rwa [← Nat.card_eq_fintype_card, hK, Nat.cast_ofNat] at this

theorem card_two_cases [Finite K] (hK : Nat.card K = 2) (a : K) : a = 0 ∨ a = 1 := by
  classical
  haveI := Fintype.ofFinite K
  have hc : Fintype.card K = 2 := by rw [← Nat.card_eq_fintype_card]; exact hK
  by_contra h
  push Not at h
  obtain ⟨ha0, ha1⟩ := h
  have h3 : ({0, 1, a} : Finset K).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair (Ne.symm ha1)]
    simp [ha0.symm, zero_ne_one]
  have := Finset.card_le_univ ({0, 1, a} : Finset K)
  omega

/-- `T = A - 1` as a linear map. -/
@[expose] def Tl {N : ℕ} (A : Matrix (Fin N) (Fin N) K) : (Fin N → K) →ₗ[K] (Fin N → K) :=
  Matrix.mulVecLin (A - 1)

theorem Tl_apply {N : ℕ} (A : Matrix (Fin N) (Fin N) K) (v : Fin N → K) :
    Tl A v = (A - 1) *ᵥ v := rfl

/-- Greedy step: adjoin `x` to `W` keeping `W ∩ T W = 0`. -/
theorem step_disjoint [Finite K] (hK : Nat.card K = 2) {N : ℕ} (A : Matrix (Fin N) (Fin N) K)
    (W : Submodule K (Fin N → K)) (x : Fin N → K)
    (hW : Disjoint W (W.map (Tl A)))
    (h1 : x ∉ W ⊔ W.map (Tl A)) (h2 : A *ᵥ x ∉ W ⊔ W.map (Tl A))
    (h3 : Tl A x ∈ W ⊔ W.map (Tl A) → Tl A x ∈ W.map (Tl A)) :
    Disjoint (W ⊔ Submodule.span K {x}) ((W ⊔ Submodule.span K {x}).map (Tl A)) := by
  have h2K := card_two_char hK
  rw [Submodule.disjoint_def]
  intro z hz hz'
  rw [Submodule.map_sup, Submodule.map_span, Set.image_singleton] at hz'
  obtain ⟨w, hw, y, hy, rfl⟩ := Submodule.mem_sup.mp hz
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hy
  obtain ⟨τ, hτ, y', hy', hzz⟩ := Submodule.mem_sup.mp hz'
  obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hy'
  have hWm : ∀ {p : Fin N → K}, p ∈ W → p ∈ W ⊔ W.map (Tl A) := fun hp =>
    Submodule.mem_sup_left hp
  have hTm : ∀ {q : Fin N → K}, q ∈ W.map (Tl A) → q ∈ W ⊔ W.map (Tl A) := fun hq =>
    Submodule.mem_sup_right hq
  rcases card_two_cases hK a with rfl | rfl <;> rcases card_two_cases hK b with rfl | rfl
  · -- a = 0, b = 0
    simp only [zero_smul, add_zero] at hzz ⊢
    have : w ∈ W ⊓ W.map (Tl A) := ⟨hw, hzz ▸ hτ⟩
    rw [Submodule.disjoint_def.mp hW w hw (hzz ▸ hτ)]
  · -- a = 0, b = 1
    simp only [zero_smul, add_zero, one_smul] at hzz ⊢
    -- w = τ + Tx
    have hTx : Tl A x ∈ W ⊔ W.map (Tl A) := by
      have : Tl A x = w - τ := by rw [← hzz]; abel
      rw [this]
      exact Submodule.sub_mem _ (hWm hw) (hTm hτ)
    have hTx' := h3 hTx
    have : w ∈ W.map (Tl A) := by
      rw [← hzz]; exact Submodule.add_mem _ hτ hTx'
    exact Submodule.disjoint_def.mp hW w hw this
  · -- a = 1, b = 0
    exfalso; apply h1
    simp only [zero_smul, add_zero, one_smul] at hzz
    have : x = τ - w := by
      have : τ = w + x := hzz
      rw [this]; abel
    rw [this]
    exact Submodule.sub_mem _ (hTm hτ) (hWm hw)
  · -- a = 1, b = 1
    exfalso; apply h2
    simp only [one_smul] at hzz
    have hAx' : A *ᵥ x = Tl A x + x := by simp [Tl_apply, Matrix.sub_mulVec]
    have hx : x = τ + Tl A x - w := by
      have : τ + Tl A x = w + x := hzz
      rw [this]; abel
    have h2v : Tl A x + Tl A x = 0 := by rw [← two_smul K (Tl A x), h2K, zero_smul]
    have : A *ᵥ x = τ - w := by
      rw [hAx']
      calc Tl A x + x = Tl A x + (τ + Tl A x - w) := by rw [← hx]
        _ = (Tl A x + Tl A x) + (τ - w) := by abel
        _ = τ - w := by rw [h2v, zero_add]
    rw [this]
    exact Submodule.sub_mem _ (hTm hτ) (hWm hw)

end CFSG.LeanEval.Ore.GLCore
