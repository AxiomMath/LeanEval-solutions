module

public import LeanEval.Ore.Lie.PSp.SiegelRepair.Defs
public import LeanEval.Ore.Lie.PSp.SiegelRepair.Move
public import LeanEval.Ore.Lie.PSp.SiegelRepair.CS.R2Big

public section

namespace CFSG.LeanEval.Ore

open CFSG.Open Matrix PSpTorus

variable {n : ℕ} {K : Type} [Field K]

/-- **Large fields** (`Nat.card K ≠ 2, 3`), `A = c·1`, `C ≠ 0`: a single `up(B₀)` move, `B₀ = B2 i j α β γ`
(`R2_big`).  For such `K` `SiegelServable` is just non-scalarity. -/
theorem repair_CS_big (hn : 3 ≤ n) [Finite K] (g : GL (Fin n ⊕ Fin n) K)
    (hg : g ∈ StatedSp n K) (hgZ : g ∉ StatedScalars (Fin n ⊕ Fin n) K)
    (h2 : Nat.card K = 2 → ¬ ∃ u v : Fin n ⊕ Fin n → K,
      vecMulVec u v = (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) - 1)
    (h3 : Nat.card K = 3 → n = 3 →
      (¬ ∃ u v : Fin n ⊕ Fin n → K, vecMulVec u v = (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) - 1) ∧
      ¬ ∃ u v : Fin n ⊕ Fin n → K, vecMulVec u v = (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) + 1)
    (C B : Matrix (Fin n) (Fin n) K) (A : GL (Fin n) K) (hD : SiegelData0 g C B A) (hC : C ≠ 0)
    (hq2 : Nat.card K ≠ 2) (hq3 : Nat.card K ≠ 3)
    (c : K) (hc : (A : Matrix (Fin n) (Fin n) K) = c • 1) : SiegelCell n K g := by
  obtain ⟨hCs, hBs, hdetA, k0, hform⟩ := hD
  obtain ⟨B₀, hB₀, hdet, hns⟩ := R2_big hn hq2 C hCs hC
  have hcn : c ^ n = 1 := by
    rw [hc, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin] at hdetA
    exact hdetA
  have hc0 : c ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by omega)] at hcn
    exact zero_ne_one hcn
  have hdet' : (c • (1 + B₀ * C)).det = 1 := by
    rw [Matrix.det_smul, hdet, mul_one, Fintype.card_fin, hcn]
  have hne : (c • (1 + B₀ * C)).det ≠ 0 := by rw [hdet']; exact one_ne_zero
  refine siegelCell_of_up g hg k0 C B A hform B₀ hB₀ 1 (Or.inl rfl)
    (Matrix.GeneralLinearGroup.mkOfDetNeZero (c • (1 + B₀ * C)) hne) hdet' ?_ ?_
  · refine ⟨fun d h => ?_, fun h => ?_, fun h => absurd h hq3⟩
    · apply hns (c⁻¹ * d)
      have := congrArg (fun M => c⁻¹ • M) h
      simpa [smul_smul, inv_mul_cancel₀ hc0] using this
    · rcases h with h | h
      · exact absurd h.1 hq2
      · exact absurd h.1 hq3
  · rw [hc, Matrix.mul_smul, Matrix.mul_one, one_smul]; rfl

end CFSG.LeanEval.Ore
