module

public import LeanEval.Ore.Lie.PSp.SiegelRepair.Defs
public import LeanEval.Ore.Lie.PSp.SiegelRepair.Move
public import LeanEval.Ore.Lie.PSp.SiegelRepair.CNegOdd2
public import LeanEval.Ore.Lie.PSp.SiegelRepair.CNeg3

public section

namespace CFSG.LeanEval.Ore

open CFSG.Open Matrix PSpTorus

variable {n : ℕ} {K : Type} [Field K]

/-- `repair_C`, `q = 3`, `A + 1` of rank 1, `A` non-scalar. -/
theorem repair_C_neg (hn : 3 ≤ n) [Finite K] (g : GL (Fin n ⊕ Fin n) K)
    (hg : g ∈ StatedSp n K) (hgZ : g ∉ StatedScalars (Fin n ⊕ Fin n) K)
    (h2 : Nat.card K = 2 → ¬ ∃ u v : Fin n ⊕ Fin n → K,
      vecMulVec u v = (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) - 1)
    (h3 : Nat.card K = 3 → n = 3 →
      (¬ ∃ u v : Fin n ⊕ Fin n → K, vecMulVec u v = (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) - 1) ∧
      ¬ ∃ u v : Fin n ⊕ Fin n → K, vecMulVec u v = (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) + 1)
    (C B : Matrix (Fin n) (Fin n) K) (A : GL (Fin n) K) (hD : SiegelData0 g C B A) (hC : C ≠ 0)
    (hq : Nat.card K = 3)
    (hA : ∀ c : K, (A : Matrix (Fin n) (Fin n) K) ≠ c • 1)
    (hr : ∃ u v : Fin n → K, vecMulVec u v = (A : Matrix (Fin n) (Fin n) K) + 1) : SiegelCell n K g := by
  obtain ⟨hCs, hBs, hdet, k0, hform⟩ := hD
  obtain ⟨u, v, huv⟩ := hr
  by_cases h3n : n = 3
  · exact repair_C_neg_three h3n g hg hgZ h3 C B A ⟨hCs, hBs, hdet, k0, hform⟩ hC hq hA ⟨u, v, huv⟩
  rcases Nat.even_or_odd n with he | ho
  · exact neg_even (by omega) he g hg k0 C B A hform hq hdet hA u v huv
  · exact neg_odd (by obtain ⟨m, hm⟩ := ho; omega) ho g hg k0 C B A hform hCs hC hq hdet hA u v huv

end CFSG.LeanEval.Ore
