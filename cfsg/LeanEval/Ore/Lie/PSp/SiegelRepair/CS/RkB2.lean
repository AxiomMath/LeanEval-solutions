module

public import LeanEval.Ore.Lie.PSp.SiegelRepair.Defs
public import LeanEval.Ore.Lie.PSp.SiegelRepair.Move
public import LeanEval.Ore.Lie.PSp.SiegelRepair.CS.CoreMain

public section

namespace CFSG.LeanEval.Ore

open CFSG.Open Matrix PSpTorus

variable {n : ℕ} {K : Type} [Field K]

theorem servable_transpose {X : Matrix (Fin n) (Fin n) K} (h : SiegelServable n K X) :
    SiegelServable n K Xᵀ := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun c hc => h1 c ?_, fun hq => ?_, fun hq => ?_⟩
  · have := congrArg Matrix.transpose hc
    simpa [Matrix.transpose_smul] using this
  · rintro ⟨u, v, e⟩
    apply h2 hq
    refine ⟨v, u, ?_⟩
    have := congrArg Matrix.transpose e
    rwa [transpose_vecMulVec', Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_transpose] at this
  · rintro ⟨u, v, e⟩
    apply h3 hq
    refine ⟨v, u, ?_⟩
    have := congrArg Matrix.transpose e
    rwa [transpose_vecMulVec', Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_transpose] at this

/-- `A = 1`, `rank C = 1`, `rank B ≥ 2`: single `low(C₀)` move, `A' = 1 - BC₀`; same algebra as `Rk2` with `C` replaced by `-B` (transpose). -/
theorem repair_CS_rkB2 (hn : 3 ≤ n) [Finite K] (g : GL (Fin n ⊕ Fin n) K)
    (hg : g ∈ StatedSp n K) (hgZ : g ∉ StatedScalars (Fin n ⊕ Fin n) K)
    (h2 : Nat.card K = 2 → ¬ ∃ u v : Fin n ⊕ Fin n → K,
      vecMulVec u v = (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) - 1)
    (h3 : Nat.card K = 3 → n = 3 →
      (¬ ∃ u v : Fin n ⊕ Fin n → K, vecMulVec u v = (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) - 1) ∧
      ¬ ∃ u v : Fin n ⊕ Fin n → K, vecMulVec u v = (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) + 1)
    (C B : Matrix (Fin n) (Fin n) K) (A : GL (Fin n) K) (hD : SiegelData0 g C B A) (hC : C ≠ 0)
    (hs : Nat.card K = 2 ∨ Nat.card K = 3)
    (hA : (A : Matrix (Fin n) (Fin n) K) = 1) (hr : ∃ u v : Fin n → K, vecMulVec u v = C)
    (hr2 : ¬ ∃ u v : Fin n → K, vecMulVec u v = B) : SiegelCell n K g := by
  obtain ⟨-, hBt, -, k0, hform⟩ := hD
  obtain ⟨S, hSs, hdetS, hServ⟩ := core_one hn hBt hr2
  have hdetT : ((1 + S * B)ᵀ).det = 1 := by rw [Matrix.det_transpose, hdetS]
  let A' : GL (Fin n) K := Matrix.GeneralLinearGroup.mk'' (1 + S * B)ᵀ
    (by rw [hdetT]; exact isUnit_one)
  have hA' : (A' : Matrix (Fin n) (Fin n) K) = (1 + S * B)ᵀ := rfl
  have hC₀ : (-S)ᵀ = -S := by rw [Matrix.transpose_neg, hSs]
  refine siegelCell_of_low g hg k0 C B A hform (-S) hC₀ 1 (Or.inl rfl) A' ?_ ?_ ?_
  · rw [hA']; exact hdetT
  · rw [hA']; exact servable_transpose hServ
  · rw [hA, hA', one_smul, one_mul, Matrix.transpose_add, Matrix.transpose_one,
      Matrix.transpose_mul, hSs, hBt]
    simp

end CFSG.LeanEval.Ore
