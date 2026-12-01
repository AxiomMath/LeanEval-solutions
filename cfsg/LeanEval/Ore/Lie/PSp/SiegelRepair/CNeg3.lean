module

public import LeanEval.Ore.Lie.PSp.SiegelRepair.CNegAux
public import LeanEval.Ore.Lie.PSp.SiegelRepair.CNeg3.Rk2
public import LeanEval.Ore.Lie.PSp.SiegelRepair.CNeg3.Rk1a
public import LeanEval.Ore.Lie.PSp.SiegelRepair.CNeg3.Rk1b

public section

namespace CFSG.LeanEval.Ore

open CFSG.Open Matrix PSpTorus

variable {n : ℕ} {K : Type} [Field K]

/-- `repair_C`, `q = 3`, `n = 3`, `A + 1` of rank 1, `A` non-scalar (up(B₀) alone is not enough; needs
the composite low/up move). -/
theorem repair_C_neg_three (hn : n = 3) [Finite K] (g : GL (Fin n ⊕ Fin n) K)
    (hg : g ∈ StatedSp n K) (hgZ : g ∉ StatedScalars (Fin n ⊕ Fin n) K)
    (h3 : Nat.card K = 3 → n = 3 →
      (¬ ∃ u v : Fin n ⊕ Fin n → K, vecMulVec u v = (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) - 1) ∧
      ¬ ∃ u v : Fin n ⊕ Fin n → K, vecMulVec u v = (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) + 1)
    (C B : Matrix (Fin n) (Fin n) K) (A : GL (Fin n) K) (hD : SiegelData0 g C B A) (hC : C ≠ 0)
    (hq : Nat.card K = 3)
    (hA : ∀ c : K, (A : Matrix (Fin n) (Fin n) K) ≠ c • 1)
    (hr : ∃ u v : Fin n → K, vecMulVec u v = (A : Matrix (Fin n) (Fin n) K) + 1) : SiegelCell n K g := by
  obtain ⟨hCs, hBs, hdet, k0, hform⟩ := hD
  obtain ⟨u, v, huv⟩ := hr
  by_cases hrk : ∃ (c : Fin n → K) (l : K), C = l • vecMulVec c c
  · obtain ⟨c, l, hCc⟩ := hrk
    have hl : l ≠ 0 := by rintro rfl; simp at hCc; exact hC hCc
    have hc : c ≠ 0 := by rintro rfl; apply hC; rw [hCc]; ext i j; simp [vecMulVec_apply]
    by_cases hcv : ∃ α : K, c = α • v
    · exact neg3_Rk1b hn g hg hgZ h3 k0 C B A hform hCs hBs hdet hC hq hA u v huv c l hl hc hCc hcv
    · push_neg at hcv
      exact neg3_Rk1a hn g hg hgZ h3 k0 C B A hform hCs hBs hdet hC hq hA u v huv c l hl hc hCc hcv
  · push_neg at hrk
    exact neg3_Rk2 hn g hg hgZ h3 k0 C B A hform hCs hBs hdet hC hq hA u v huv hrk

end CFSG.LeanEval.Ore
