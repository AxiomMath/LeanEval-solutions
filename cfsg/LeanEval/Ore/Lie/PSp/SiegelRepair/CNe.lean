module

public import LeanEval.Ore.Lie.PSp.SiegelRepair.CScalar
public import LeanEval.Ore.Lie.PSp.SiegelRepair.CTrans
public import LeanEval.Ore.Lie.PSp.SiegelRepair.CNeg

public section

namespace CFSG.LeanEval.Ore

open CFSG.Open Matrix PSpTorus

variable {n : ℕ} {K : Type} [Field K]

/-- Case `C ≠ 0`: split by the reason `A` is not servable (`CScalar`, `CTrans`, `CNeg`). -/
theorem repair_C (hn : 3 ≤ n) [Finite K] (g : GL (Fin n ⊕ Fin n) K)
    (hg : g ∈ StatedSp n K) (hgZ : g ∉ StatedScalars (Fin n ⊕ Fin n) K)
    (h2 : Nat.card K = 2 → ¬ ∃ u v : Fin n ⊕ Fin n → K,
      vecMulVec u v = (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) - 1)
    (h3 : Nat.card K = 3 → n = 3 →
      (¬ ∃ u v : Fin n ⊕ Fin n → K, vecMulVec u v = (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) - 1) ∧
      ¬ ∃ u v : Fin n ⊕ Fin n → K, vecMulVec u v = (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) + 1)
    (C B : Matrix (Fin n) (Fin n) K) (A : GL (Fin n) K) (hD : SiegelData0 g C B A) (hC : C ≠ 0)
    (hbad : ¬ SiegelServable n K (A : Matrix (Fin n) (Fin n) K)) : SiegelCell n K g := by
  by_cases hs : ∀ c : K, (A : Matrix (Fin n) (Fin n) K) ≠ c • 1
  · unfold SiegelServable at hbad
    by_cases ht : ((Nat.card K = 2 ∧ n ≤ 5) ∨ (Nat.card K = 3 ∧ n = 3)) →
        ¬ ∃ u v : Fin n → K, vecMulVec u v = (A : Matrix (Fin n) (Fin n) K) - 1
    · have hq3 : Nat.card K = 3 ∧ ∃ u v : Fin n → K, vecMulVec u v = (A : Matrix (Fin n) (Fin n) K) + 1 := by
        by_contra hcon
        exact hbad ⟨hs, ht, fun h => by_contra fun hh => hcon ⟨h, by simpa using hh⟩⟩
      exact repair_C_neg hn g hg hgZ h2 h3 C B A hD hC hq3.1 hs hq3.2
    · push_neg at ht
      exact repair_C_trans hn g hg hgZ h2 h3 C B A hD hC ht.1 hs ht.2
  · push_neg at hs
    obtain ⟨c, hc⟩ := hs
    exact repair_C_scalar hn g hg hgZ h2 h3 C B A hD hC c hc

end CFSG.LeanEval.Ore
