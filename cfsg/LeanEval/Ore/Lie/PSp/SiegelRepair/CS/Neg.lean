module

public import LeanEval.Ore.Lie.PSp.SiegelRepair.Defs
public import LeanEval.Ore.Lie.PSp.SiegelRepair.Move

/-!
# Sign flip for the Siegel repair

`SiegelData0 g C B (-1)` is `SiegelData0 (-g) C B 1`, and a cell for `-g` is a cell for `g` (with `ε ↦ -ε`).
-/

public section

namespace CFSG.LeanEval.Ore

open CFSG.Open Matrix PSpTorus

variable {n : ℕ} {K : Type} [Field K]

lemma neg_mem_stated [Finite K] {g : GL (Fin n ⊕ Fin n) K} (hg : g ∈ StatedSp n K) :
    -g ∈ StatedSp n K := by
  have h1 : (-1 : GL (Fin n ⊕ Fin n) K) ∈ StatedSp n K := by
    have hs : IsSp (-1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) := by simp [IsSp]
    have : (-1 : GL (Fin n ⊕ Fin n) K) = ((spGL (-1) hs : StatedSp n K) : GL (Fin n ⊕ Fin n) K) :=
      Units.ext (by simp [spGL_coe])
    rw [this]; exact (spGL (-1) hs).2
  have : -g = (-1) * g := by simp
  rw [this]
  exact Subgroup.mul_mem _ h1 hg

lemma siegelCell_of_neg [Finite K] (g : GL (Fin n ⊕ Fin n) K)
    (h : SiegelCell n K (-g)) : SiegelCell n K g := by
  obtain ⟨k, hk, ε, hε, C, B, A, hC, hB, hdet, hS, e⟩ := h
  refine ⟨k, hk, -ε, ?_, C, B, A, hC, hB, hdet, hS, ?_⟩
  · rcases hε with rfl | rfl <;> simp
  · have : (k * (-g) * k⁻¹ : GL (Fin n ⊕ Fin n) K) = -(k * g * k⁻¹) := by simp
    rw [this, Units.val_neg] at e
    rw [neg_smul, ← e]; simp

lemma siegelData0_neg [Finite K] {g : GL (Fin n ⊕ Fin n) K} {C B : Matrix (Fin n) (Fin n) K}
    {A : GL (Fin n) K} (hD : SiegelData0 g C B A) (hA : (A : Matrix (Fin n) (Fin n) K) = -1) :
    SiegelData0 (-g) C B 1 := by
  obtain ⟨hC, hB, hdet, k, hk⟩ := hD
  refine ⟨hC, hB, by simp, k, ?_⟩
  have : (((k : StatedSp n K) : GL (Fin n ⊕ Fin n) K) * (-g) *
      ((k : StatedSp n K) : GL (Fin n ⊕ Fin n) K)⁻¹ : GL (Fin n ⊕ Fin n) K) =
      -(((k : StatedSp n K) : GL (Fin n ⊕ Fin n) K) * g *
      ((k : StatedSp n K) : GL (Fin n ⊕ Fin n) K)⁻¹) := by simp
  rw [this, Units.val_neg, hk]
  have hinv : ((A⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) = -1 := by
    rw [spLev_inv_coe, hA]
    exact Matrix.inv_eq_right_inv (by simp)
  have hl : spLev A = -(spLev (1 : GL (Fin n) K)) := by
    unfold spLev
    rw [hA, hinv]
    simp only [Matrix.transpose_neg, Matrix.transpose_one, Units.val_one, inv_one, Matrix.fromBlocks_neg,
      neg_zero]
  rw [hl]; simp


lemma neg_hgZ [Finite K] {g : GL (Fin n ⊕ Fin n) K} (hgZ : g ∉ StatedScalars (Fin n ⊕ Fin n) K) :
    -g ∉ StatedScalars (Fin n ⊕ Fin n) K := by
  intro h
  apply hgZ
  have h1 : (-1 : GL (Fin n ⊕ Fin n) K) ∈ StatedScalars (Fin n ⊕ Fin n) K :=
    ⟨-1, Units.ext (by
      simp only [Matrix.GeneralLinearGroup.coe_scalar, Units.val_neg, Units.val_one]
      ext i j
      by_cases hij : i = j <;> simp [Matrix.diagonal, hij])⟩
  have : g = (-1) * (-g) := by simp
  rw [this]
  exact Subgroup.mul_mem _ h1 h

lemma neg_h3 [Finite K] {g : GL (Fin n ⊕ Fin n) K}
    (h3 : Nat.card K = 3 → n = 3 →
      (¬ ∃ u v : Fin n ⊕ Fin n → K, vecMulVec u v = (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) - 1) ∧
      ¬ ∃ u v : Fin n ⊕ Fin n → K, vecMulVec u v = (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) + 1) :
    Nat.card K = 3 → n = 3 →
      (¬ ∃ u v : Fin n ⊕ Fin n → K, vecMulVec u v = ((-g : GL (Fin n ⊕ Fin n) K) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) - 1) ∧
      ¬ ∃ u v : Fin n ⊕ Fin n → K, vecMulVec u v = ((-g : GL (Fin n ⊕ Fin n) K) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) + 1 := by
  intro hq hn
  obtain ⟨h1, h2⟩ := h3 hq hn
  rw [Units.val_neg]
  refine ⟨?_, ?_⟩
  · rintro ⟨u, v, e⟩
    apply h2
    refine ⟨-u, v, ?_⟩
    have : vecMulVec (-u) v = -vecMulVec u v := by ext i j; simp [vecMulVec]
    rw [this, e]; abel
  · rintro ⟨u, v, e⟩
    apply h1
    refine ⟨-u, v, ?_⟩
    have : vecMulVec (-u) v = -vecMulVec u v := by ext i j; simp [vecMulVec]
    rw [this, e]; abel

lemma neg_h2 [Finite K] {g : GL (Fin n ⊕ Fin n) K} (hne : (-1 : K) ≠ 1)
    (h2 : Nat.card K = 2 → ¬ ∃ u v : Fin n ⊕ Fin n → K,
      vecMulVec u v = (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) - 1) :
    Nat.card K = 2 → ¬ ∃ u v : Fin n ⊕ Fin n → K,
      vecMulVec u v = ((-g : GL (Fin n ⊕ Fin n) K) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) - 1 := by
  intro hq
  exfalso
  classical
  haveI := Fintype.ofFinite K
  have h3 : ({-1, 0, 1} : Finset K).card = 3 := by
    rw [Finset.card_eq_three]
    exact ⟨-1, 0, 1, neg_ne_zero.2 one_ne_zero, hne, zero_ne_one, rfl⟩
  have := Finset.card_le_univ ({-1, 0, 1} : Finset K)
  rw [Fintype.card_eq_nat_card, hq] at this
  omega

end CFSG.LeanEval.Ore
