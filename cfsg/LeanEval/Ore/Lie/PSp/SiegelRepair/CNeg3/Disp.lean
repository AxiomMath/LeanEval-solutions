module

public import LeanEval.Ore.Lie.PSp.SiegelRepair.CScalar
public import LeanEval.Ore.Lie.PSp.SiegelRepair.CTrans
public import LeanEval.Ore.Lie.PSp.SiegelRepair.CNeg3.Rk2

/-!
# Dispatch on the type of `A` for data with `rank C ≥ 2` (q = 3, n = 3)
-/

public section

namespace CFSG.LeanEval.Ore

open CFSG.Open Matrix PSpTorus

variable {n : ℕ} {K : Type} [Field K]

theorem cell_of_rank2 (hn : n = 3) [Finite K] (hq : Nat.card K = 3) (g : GL (Fin n ⊕ Fin n) K)
    (hg : g ∈ StatedSp n K) (hgZ : g ∉ StatedScalars (Fin n ⊕ Fin n) K)
    (h3 : Nat.card K = 3 → n = 3 →
      (¬ ∃ u v : Fin n ⊕ Fin n → K, vecMulVec u v = (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) - 1) ∧
      ¬ ∃ u v : Fin n ⊕ Fin n → K, vecMulVec u v = (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) + 1)
    (C B : Matrix (Fin n) (Fin n) K) (A : GL (Fin n) K) (hD : SiegelData0 g C B A) (hC : C ≠ 0)
    (hrk : ∀ (c : Fin n → K) (l : K), C ≠ l • vecMulVec c c) : SiegelCell n K g := by
  have h2 : Nat.card K = 2 → ¬ ∃ u v : Fin n ⊕ Fin n → K,
      vecMulVec u v = (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) - 1 := fun h => by omega
  have hn3 : 3 ≤ n := by omega
  by_cases hserv : SiegelServable n K (A : Matrix (Fin n) (Fin n) K)
  · obtain ⟨hCs, hBs, hdet, k, hk⟩ := hD
    exact ⟨k, k.2, 1, Or.inl rfl, C, B, A, hCs, hBs, hdet, hserv, by simpa using hk⟩
  by_cases hs : ∀ c : K, (A : Matrix (Fin n) (Fin n) K) ≠ c • 1
  · unfold SiegelServable at hserv
    by_cases ht : ((Nat.card K = 2 ∧ n ≤ 5) ∨ (Nat.card K = 3 ∧ n = 3)) →
        ¬ ∃ u v : Fin n → K, vecMulVec u v = (A : Matrix (Fin n) (Fin n) K) - 1
    · have hq3 : ∃ u v : Fin n → K, vecMulVec u v = (A : Matrix (Fin n) (Fin n) K) + 1 := by
        by_contra hcon
        exact hserv ⟨hs, ht, fun _ h => by
          obtain ⟨u, v, e⟩ := h
          exact hcon ⟨u, v, e⟩⟩
      obtain ⟨hCs, hBs, hdet, k0, hform⟩ := hD
      obtain ⟨u, v, huv⟩ := hq3
      exact neg3_Rk2 hn g hg hgZ h3 k0 C B A hform hCs hBs hdet hC hq hs u v huv hrk
    · push_neg at ht
      exact repair_C_trans hn3 g hg hgZ h2 h3 C B A hD hC ht.1 hs ht.2
  · push_neg at hs
    obtain ⟨c, hc⟩ := hs
    exact repair_C_scalar hn3 g hg hgZ h2 h3 C B A hD hC c hc

end CFSG.LeanEval.Ore
