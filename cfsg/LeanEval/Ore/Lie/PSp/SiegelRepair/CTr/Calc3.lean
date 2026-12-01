module

public import LeanEval.Ore.Lie.PSp.SiegelRepair.Defs

/-!
# Servability from nonzero `2×2` minors (`n = 3`)
-/

public section

namespace CFSG.LeanEval.Ore

open Matrix

variable {K : Type} [Field K]

lemma minor_vecMulVec {m : ℕ} (x y : Fin m → K) (i j k l : Fin m) :
    vecMulVec x y i j * vecMulVec x y k l - vecMulVec x y i l * vecMulVec x y k j = 0 := by
  simp only [vecMulVec_apply]; ring

lemma servable_of_witness {m : ℕ} {P : Matrix (Fin m) (Fin m) K}
    (h0 : (∃ i j, i ≠ j ∧ P i j ≠ 0) ∨ ∃ i j, P i i ≠ P j j)
    (h1 : ∃ i j k l, (P - 1) i j * (P - 1) k l - (P - 1) i l * (P - 1) k j ≠ 0)
    (h3 : Nat.card K = 3 → ∃ i j k l, (P + 1) i j * (P + 1) k l - (P + 1) i l * (P + 1) k j ≠ 0) :
    SiegelServable m K P := by
  refine ⟨?_, ?_, ?_⟩
  · intro c hc
    rcases h0 with ⟨i, j, hij, h⟩ | ⟨i, j, h⟩
    · apply h; rw [hc]; simp [Matrix.one_apply, hij]
    · apply h; rw [hc]; simp
  · rintro - ⟨x, y, h⟩
    obtain ⟨i, j, k, l, hne⟩ := h1
    apply hne
    rw [← h]; exact minor_vecMulVec x y i j k l
  · intro hc ⟨x, y, h⟩
    obtain ⟨i, j, k, l, hne⟩ := h3 hc
    apply hne
    rw [← h]; exact minor_vecMulVec x y i j k l

end CFSG.LeanEval.Ore
