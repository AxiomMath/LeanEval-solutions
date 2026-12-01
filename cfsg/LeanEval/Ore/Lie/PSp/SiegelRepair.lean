module

public import LeanEval.Ore.Lie.PSp.SiegelRepair.CNe
public import LeanEval.Ore.Lie.PSp.SiegelRepair.BNe
public import LeanEval.Ore.Lie.PSp.SiegelRepair.BC0

/-!
# Siegel repair for `Sp_{2n}(K)`: assembly

Case split `C ≠ 0` / `C = 0 ∧ B ≠ 0` / `B = C = 0` (see `SiegelRepair/Defs.lean`).
-/

public section

namespace CFSG.LeanEval.Ore

open CFSG.Open Matrix PSpTorus

variable {n : ℕ} {K : Type} [Field K]

theorem siegel_repair (hn : 3 ≤ n) [Finite K] (g : GL (Fin n ⊕ Fin n) K) (hg : g ∈ StatedSp n K)
    (hgZ : g ∉ StatedScalars (Fin n ⊕ Fin n) K)
    (h2 : Nat.card K = 2 → ¬ ∃ u v : Fin n ⊕ Fin n → K,
      vecMulVec u v = (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) - 1)
    (h3 : Nat.card K = 3 → n = 3 →
      (¬ ∃ u v : Fin n ⊕ Fin n → K, vecMulVec u v = (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) - 1) ∧
      ¬ ∃ u v : Fin n ⊕ Fin n → K, vecMulVec u v = (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) + 1)
    (C B : Matrix (Fin n) (Fin n) K) (A : GL (Fin n) K) (hD : SiegelData g C B A)
    (hbad : ¬ SiegelServable n K (A : Matrix (Fin n) (Fin n) K)) : SiegelCell n K g := by
  by_cases hC : C = 0
  · by_cases hB : B = 0
    · exact repair_BC0 hn g hg hgZ h2 h3 C B A hD hbad hC hB
    · exact repair_B hn g hg hgZ h2 h3 C B A hD hbad hC hB
  · exact repair_C hn g hg hgZ h2 h3 C B A hD.toData0 hC hbad

end CFSG.LeanEval.Ore
