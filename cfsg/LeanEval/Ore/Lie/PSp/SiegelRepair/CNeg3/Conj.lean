module

public import LeanEval.Ore.Lie.PSp.SiegelRepair.Swap
public import LeanEval.Ore.Lie.PSp.SiegelRepair.CS.Neg

/-!
# Conjugation invariance of the hypotheses `hgZ`, `h3` (and the cell conclusion)
-/

public section

namespace CFSG.LeanEval.Ore

open CFSG.Open Matrix PSpTorus

variable {n : ℕ} {K : Type} [Field K]

lemma hgZ_conj [Finite K] (g : GL (Fin n ⊕ Fin n) K) (s : GL (Fin n ⊕ Fin n) K)
    (hgZ : g ∉ StatedScalars (Fin n ⊕ Fin n) K) : s * g * s⁻¹ ∉ StatedScalars (Fin n ⊕ Fin n) K := by
  intro hmem
  apply hgZ
  have := (inferInstance : (StatedScalars (Fin n ⊕ Fin n) K).Normal).conj_mem _ hmem s⁻¹
  simpa [mul_assoc] using this

lemma h3_conj [Finite K] (g : GL (Fin n ⊕ Fin n) K) (s : GL (Fin n ⊕ Fin n) K)
    (h3 : Nat.card K = 3 → n = 3 →
      (¬ ∃ u v : Fin n ⊕ Fin n → K, vecMulVec u v = (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) - 1) ∧
      ¬ ∃ u v : Fin n ⊕ Fin n → K, vecMulVec u v = (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) + 1) :
    Nat.card K = 3 → n = 3 →
      (¬ ∃ u v : Fin n ⊕ Fin n → K,
        vecMulVec u v = ((s * g * s⁻¹ : GL (Fin n ⊕ Fin n) K) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) - 1) ∧
      ¬ ∃ u v : Fin n ⊕ Fin n → K,
        vecMulVec u v = ((s * g * s⁻¹ : GL (Fin n ⊕ Fin n) K) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) + 1 := by
  intro hc hn3
  obtain ⟨hm, hp⟩ := h3 hc hn3
  refine ⟨?_, ?_⟩
  · rintro ⟨u, v, h⟩
    refine hm ⟨_, _, conj_vecMulVec s.val (s⁻¹).val g.val (-1) u v
      (Units.inv_mul _) (by simp [← Matrix.mul_assoc, Units.inv_mul]) ?_ |>.trans (sub_eq_add_neg _ _).symm⟩
    simpa [sub_eq_add_neg, mul_assoc] using h
  · rintro ⟨u, v, h⟩
    refine hp ⟨_, _, conj_vecMulVec s.val (s⁻¹).val g.val 1 u v
      (Units.inv_mul _) (by simp [← Matrix.mul_assoc, Units.inv_mul]) ?_⟩
    simpa [mul_assoc] using h

end CFSG.LeanEval.Ore
