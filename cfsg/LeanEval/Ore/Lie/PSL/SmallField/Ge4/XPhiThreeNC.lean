module

public import LeanEval.Ore.Lie.PSL.SmallField.Ge4.XPhiDef
public import LeanEval.Ore.Lie.PSL.SmallField.Ge4.XPhiNCStruct
public import LeanEval.Ore.Lie.PSL.SmallField.Ge4.XPhiNCRankOne

/-!
# `XPhiData` for `N = 3` when `T = A - 1` is NOT cyclic (self-contained, dispatchable)

`T` non-cyclic on `K³` with `A` non-scalar and `rank T ≥ 2`: the minimal polynomial of `T` has degree 2 and
`T ~ a ⊕ a ⊕ b` (`b ≠ a`) or `T ~ J₂(a) ⊕ (a)`, and `rank T ≥ 2` forces `a ≠ 0` resp. `a ≠ 0, b` arbitrary...
Give explicit `x, φ, w₁, w₂, w₃` (pencil of planes through `K·Tx`; `q ≥ 4` makes the avoided planes
`∋ x`, `∋ κ`, `⊇ im T` leave a choice).  Numerics (python, q = 4, 5, all ρ, κ) confirm the statement.
-/

public section

namespace CFSG.LeanEval.Ore

open Matrix

theorem xphi_three_noncyclic (K : Type) [Field K] [Finite K] (h4 : 4 ≤ Nat.card K)
    (A : Matrix (Fin 3) (Fin 3) K) (hA : GoodMat A) (hdet : A.det = 1)
    (hnc : ∀ x : Fin 3 → K, ¬ LinearIndependent K ![x, (A - 1) *ᵥ x, (A - 1) *ᵥ ((A - 1) *ᵥ x)])
    (ρ κ : Fin 3 → K) (hρ : ρ ≠ 0) (hκ : κ ≠ 0) : XPhiData A ρ κ := by
  obtain ⟨l, u, ψ, h⟩ := rankone_structure (A - 1) hnc (fun c hc => hA.1 (c + 1) (by
    rw [add_smul, one_smul, ← hc]; abel))
  refine xphi_of_rankone h4 A hA hdet (l + 1) u ψ (fun v => ?_) ρ κ hρ hκ
  have := h v
  rw [Matrix.sub_mulVec, Matrix.one_mulVec] at this
  have h2 : A *ᵥ v = l • v + ψ v • u + v := by rw [← this]; abel
  rw [h2, add_smul, one_smul]; abel

end CFSG.LeanEval.Ore
