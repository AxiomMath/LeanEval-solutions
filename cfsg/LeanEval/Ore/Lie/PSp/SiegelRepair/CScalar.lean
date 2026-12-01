module

public import LeanEval.Ore.Lie.PSp.SiegelRepair.Defs
public import LeanEval.Ore.Lie.PSp.SiegelRepair.Move
public import LeanEval.Ore.Lie.PSp.SiegelRepair.CS.Gen
public import LeanEval.Ore.Lie.PSp.SiegelRepair.CS.Rk2
public import LeanEval.Ore.Lie.PSp.SiegelRepair.CS.RkB2
public import LeanEval.Ore.Lie.PSp.SiegelRepair.CS.Rk11
public import LeanEval.Ore.Lie.PSp.SiegelRepair.CS.Trv
public import LeanEval.Ore.Lie.PSp.SiegelRepair.CS.Neg
public import Mathlib.Tactic.LinearCombination

public section

namespace CFSG.LeanEval.Ore

open CFSG.Open Matrix PSpTorus

variable {n : ℕ} {K : Type} [Field K]

/-- `A = 1`: split by the ranks of `C` and `B`. -/
theorem repair_CS_one (hn : 3 ≤ n) [Finite K] (g : GL (Fin n ⊕ Fin n) K)
    (hg : g ∈ StatedSp n K) (hgZ : g ∉ StatedScalars (Fin n ⊕ Fin n) K)
    (h2 : Nat.card K = 2 → ¬ ∃ u v : Fin n ⊕ Fin n → K,
      vecMulVec u v = (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) - 1)
    (h3 : Nat.card K = 3 → n = 3 →
      (¬ ∃ u v : Fin n ⊕ Fin n → K, vecMulVec u v = (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) - 1) ∧
      ¬ ∃ u v : Fin n ⊕ Fin n → K, vecMulVec u v = (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) + 1)
    (C B : Matrix (Fin n) (Fin n) K) (A : GL (Fin n) K) (hD : SiegelData0 g C B A) (hC : C ≠ 0)
    (hs : Nat.card K = 2 ∨ Nat.card K = 3)
    (hA : (A : Matrix (Fin n) (Fin n) K) = 1) : SiegelCell n K g := by
  by_cases hr : ∃ u v : Fin n → K, vecMulVec u v = C
  · by_cases hr2 : ∃ u v : Fin n → K, vecMulVec u v = B
    · by_cases hB : B = 0
      · exact repair_CS_trv hn g hg hgZ h2 h3 C B A hD hC hs hA hr hB
      · exact repair_CS_rk11 hn g hg hgZ h2 h3 C B A hD hC hs hA hr hr2 hB
    · exact repair_CS_rkB2 hn g hg hgZ h2 h3 C B A hD hC hs hA hr hr2
  · exact repair_CS_rk2 hn g hg hgZ h2 h3 C B A hD hC hs hA hr

lemma small_scalar [Finite K] (hs : Nat.card K = 2 ∨ Nat.card K = 3) (c : K) (hc0 : c ≠ 0) :
    c = 1 ∨ c = -1 := by
  classical
  by_contra hcon
  push_neg at hcon
  obtain ⟨h1, h1'⟩ := hcon
  haveI := Fintype.ofFinite K
  have hcard : Fintype.card K = Nat.card K := Fintype.card_eq_nat_card
  have h3 : ({0, 1, c} : Finset K).card = 3 := by
    rw [Finset.card_eq_three]
    exact ⟨0, 1, c, zero_ne_one, hc0.symm, h1.symm, rfl⟩
  have hle := Finset.card_le_univ ({0, 1, c} : Finset K)
  rcases hs with hs | hs
  · omega
  · have hall : ∀ x : K, x = 0 ∨ x = 1 ∨ x = c := by
      intro x
      have hsub : ({0, 1, c} : Finset K) = Finset.univ :=
        Finset.eq_univ_of_card _ (by omega)
      have : x ∈ ({0, 1, c} : Finset K) := by rw [hsub]; exact Finset.mem_univ x
      simpa using this
    have hm : (-1 : K) = 1 := by
      rcases hall (-1) with h | h | h
      · exact absurd h (neg_ne_zero.2 one_ne_zero)
      · exact h
      · exact absurd h.symm h1'
    rcases hall (c + 1) with h | h | h
    · exact h1' (by linear_combination h)
    · exact hc0 (by linear_combination h)
    · exact one_ne_zero (by linear_combination h)

/-- `repair_C`, `A = c·1`. -/
theorem repair_C_scalar (hn : 3 ≤ n) [Finite K] (g : GL (Fin n ⊕ Fin n) K)
    (hg : g ∈ StatedSp n K) (hgZ : g ∉ StatedScalars (Fin n ⊕ Fin n) K)
    (h2 : Nat.card K = 2 → ¬ ∃ u v : Fin n ⊕ Fin n → K,
      vecMulVec u v = (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) - 1)
    (h3 : Nat.card K = 3 → n = 3 →
      (¬ ∃ u v : Fin n ⊕ Fin n → K, vecMulVec u v = (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) - 1) ∧
      ¬ ∃ u v : Fin n ⊕ Fin n → K, vecMulVec u v = (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) + 1)
    (C B : Matrix (Fin n) (Fin n) K) (A : GL (Fin n) K) (hD : SiegelData0 g C B A) (hC : C ≠ 0)
    (c : K) (hc : (A : Matrix (Fin n) (Fin n) K) = c • 1) : SiegelCell n K g := by
  by_cases hbig : Nat.card K ≠ 2 ∧ Nat.card K ≠ 3
  · exact repair_CS_big hn g hg hgZ h2 h3 C B A hD hC hbig.1 hbig.2 c hc
  · have hs : Nat.card K = 2 ∨ Nat.card K = 3 := by
      by_contra h; push_neg at h; exact hbig h
    have hc0 : c ≠ 0 := by
      obtain ⟨_, _, hdetA, _⟩ := hD
      intro h0
      rw [hc, h0, zero_smul] at hdetA
      haveI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
      have : (0 : Matrix (Fin n) (Fin n) K).det = 0 := Matrix.det_zero
      rw [this] at hdetA
      exact zero_ne_one hdetA
    rcases small_scalar hs c hc0 with h1 | h1'
    · subst h1
      exact repair_CS_one hn g hg hgZ h2 h3 C B A hD hC hs (by simpa using hc)
    · subst h1'
      have hA' : (A : Matrix (Fin n) (Fin n) K) = -1 := by simpa using hc
      by_cases hne : (-1 : K) = 1
      · exact repair_CS_one hn g hg hgZ h2 h3 C B A hD hC hs (by rw [hA']; have := congrArg (fun x : K => x • (1 : Matrix (Fin n) (Fin n) K)) hne; simpa using this)
      · refine siegelCell_of_neg g ?_
        exact repair_CS_one hn (-g) (neg_mem_stated hg) (neg_hgZ hgZ) (neg_h2 hne h2) (neg_h3 h3) C B 1
          (siegelData0_neg hD hA') hC hs (by simp)

end CFSG.LeanEval.Ore
