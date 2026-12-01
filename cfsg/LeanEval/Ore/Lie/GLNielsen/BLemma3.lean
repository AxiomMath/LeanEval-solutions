module

public import LeanEval.Ore.Lie.GLNielsen.BLemma2

/-!
# The B-lemma, general size
-/

public section

namespace CFSG.LeanEval.Ore.GLNielsen

open Matrix Polynomial CFSG.LeanEval.Ore.GLCore

variable {K : Type*} [Field K]

/-- B-lemma: `Λ' * S⁻¹` can be made cyclic of characteristic polynomial `f`, where `Λ` is block upper
triangular with lower triangular diagonal blocks (split at `m`) and the free block is rows `< m`,
columns `≥ m`. -/
theorem exists_X_cyc {s : ℕ} [NeZero s] (m : ℕ) (hm : 0 < m) (hms : m < s)
    (Λ : Matrix (Fin s) (Fin s) K)
    (hlow : ∀ i j : Fin s, ((i.val < m ↔ j.val < m) → i < j → Λ i j = 0))
    (hblk : ∀ i j : Fin s, m ≤ i.val → j.val < m → Λ i j = 0) (hd : ∀ i, Λ i i ≠ 0)
    {f : K[X]} (hf : f.Monic) (hfd : f.natDegree = s) (hf0 : f.coeff 0 = - Λ.det) :
    ∃ Λ' : Matrix (Fin s) (Fin s) K,
      (∀ i j : Fin s, ¬ (i.val < m ∧ m ≤ j.val) → Λ' i j = Λ i j) ∧
      IsCyc (Λ' * (cycS K s).transpose) f := by
  obtain ⟨n, rfl⟩ : ∃ n, s = n + 1 := ⟨s - 1, by have := NeZero.pos s; omega⟩
  exact exists_X_cyc_succ m hm hms Λ hlow hblk hd hf hfd hf0

end CFSG.LeanEval.Ore.GLNielsen
