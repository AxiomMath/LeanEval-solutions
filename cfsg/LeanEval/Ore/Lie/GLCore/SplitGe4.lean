module

public import LeanEval.Ore.Lie.GLCore.Split
public import LeanEval.Ore.Lie.GLCore.SplitGe4A

/-!
# The d = 2 split lemma over fields with at least 4 elements (for PSU over 𝔽_{q²}, Ω odd at q = 5)

`GoodG A := A = 1 ∨ ∀ λ, 2 ≤ rank (A - λ)` (no scalar-plus-rank-one).  Numerics over 𝔽₅ (d = 2):
N = 6: no failures; N = 5: fails for `−I₃ ⊕ μ I₂`, hence `4 ≤ n`.  Larger fields make the avoidance
counting easier (cf. `Ge4/Union.lean`: V is not a union of `≤ |K|` proper subspaces).
-/

public section

namespace CFSG.LeanEval.Ore.GLCore

open Matrix Polynomial

variable {K : Type*} [Field K]

theorem split_ge4 [Finite K] (h4 : 4 ≤ Nat.card K) (n : ℕ) (hn : 4 ≤ n)
    (A : Matrix (Fin (2 + n)) (Fin (2 + n)) K) (hdet : A.det = 1) (hA : GoodG A) (h1 : A ≠ 1)
    (c0 r0 : Fin (2 + n) → K) (hc : c0 ≠ 0) (hr : r0 ≠ 0) :
    SplitData 2 A c0 r0 GoodG := by
  have hA' : ∀ c : K, 2 ≤ (A - c • 1).rank := by
    rcases hA with h | h
    · exact absurd h h1
    · exact h
  obtain ⟨l1, l2, hL⟩ := exists_goodL h4 n hn A hdet hA' c0 r0 hc hr
  obtain ⟨x1, x2, hW⟩ := exists_goodW h4 n hn A hdet c0 r0 hr l1 l2 hL
  exact splitData_of_goodLW n hn A hdet hA' h1 c0 r0 l1 l2 x1 x2 hL hW

end CFSG.LeanEval.Ore.GLCore
