module

public import LeanEval.Ore.Lie.GLNielsen.ETune12

/-!
# The tuning lemma, general size
-/

public section

namespace CFSG.LeanEval.Ore.GLNielsen

open Matrix Polynomial CFSG.LeanEval.Ore.GLCore

variable {K : Type*} [Field K]

/-- Tuning lemma: replacing the block (rows `< m`, columns `≥ m`) of an upper triangular `U` we can
make `S * U'` cyclic with characteristic polynomial `g`, provided `g₀ = -det U`. -/
theorem exists_Z_cyc {s : ℕ} [NeZero s] (m : ℕ) (hm : 0 < m) (hms : m < s)
    (U : Matrix (Fin s) (Fin s) K) (hU : ∀ i j : Fin s, j < i → U i j = 0) (hd : ∀ i, U i i ≠ 0)
    {g : K[X]} (hg : g.Monic) (hgd : g.natDegree = s) (hg0 : g.coeff 0 = - U.det) :
    ∃ U' : Matrix (Fin s) (Fin s) K,
      (∀ i j : Fin s, ¬ (i.val < m ∧ m ≤ j.val) → U' i j = U i j) ∧
      IsCyc (cycS K s * U') g := by
  obtain ⟨n, rfl⟩ : ∃ n, s = n + 1 := ⟨s - 1, by have := NeZero.pos s; omega⟩
  exact exists_Z_cyc_succ m hm hms U hU hd hg hgd hg0

end CFSG.LeanEval.Ore.GLNielsen
