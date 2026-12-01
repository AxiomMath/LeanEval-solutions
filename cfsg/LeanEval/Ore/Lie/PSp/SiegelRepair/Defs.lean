module

public import LeanEval.Ore.Lie.PSp.SiegelExtract

/-!
# Siegel repair: common definitions

`sp_siegel_extract` gives `k g k⁻¹ = low(C)·Lev(A)·up(B)` with `A = L·U`.  If `A` is not `SiegelServable`
(in Gauss form: `A = 1`, or `A` a transvection at `(q,n) ∈ {(2,3),(2,4),(2,5),(3,3)}`, or `-transvection` at
`q = 3`) the three case lemmas `repair_C`, `repair_B`, `repair_BC0` (files `CNe.lean`, `BNe.lean`, `BC0.lean`)
produce another cell.

Repair moves (numerics `numerics/psp-bigcell/sp2.py`): conjugating `low(C)Lev(A)up(B)` by `up(B₀)` gives Levi
part `A' = (1 + B₀C)A` (new `C' = C(1+B₀C)⁻¹`); by `low(C₀)` gives `A' = A(1 - BC₀)`.  `rank(g - 1) = rank B + rank C`
when `A = 1`; for rank-one `C` (and `B = 0`) `g` is a transvection and only `ε = -1` (sign flip) can work.
-/

public section

namespace CFSG.LeanEval.Ore

open CFSG.Open Matrix PSpTorus

variable {n : ℕ} {K : Type} [Field K]

/-- the data produced by `sp_siegel_extract` for `g` -/
@[expose] def SiegelData [Finite K] (g : GL (Fin n ⊕ Fin n) K) (C B : Matrix (Fin n) (Fin n) K)
    (A : GL (Fin n) K) : Prop :=
  Cᵀ = C ∧ Bᵀ = B ∧ (A : Matrix (Fin n) (Fin n) K).det = 1 ∧
  (∃ L U : Matrix (Fin n) (Fin n) K, L.BlockTriangular OrderDual.toDual ∧ (∀ i, L i i = 1) ∧
    U.BlockTriangular id ∧ (∀ i, U i i = 1) ∧ (A : Matrix (Fin n) (Fin n) K) = L * U) ∧
  ∃ k : StatedSp n K, (((k : StatedSp n K) : GL (Fin n ⊕ Fin n) K) * g *
      ((k : StatedSp n K) : GL (Fin n ⊕ Fin n) K)⁻¹ : GL (Fin n ⊕ Fin n) K) =
    (spLow C * spLev A * spUp B : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K)


/-- `SiegelData` without the `A = L·U` field (stable under conjugation by `J`). -/
@[expose] def SiegelData0 [Finite K] (g : GL (Fin n ⊕ Fin n) K) (C B : Matrix (Fin n) (Fin n) K)
    (A : GL (Fin n) K) : Prop :=
  Cᵀ = C ∧ Bᵀ = B ∧ (A : Matrix (Fin n) (Fin n) K).det = 1 ∧
  ∃ k : StatedSp n K, (((k : StatedSp n K) : GL (Fin n ⊕ Fin n) K) * g *
      ((k : StatedSp n K) : GL (Fin n ⊕ Fin n) K)⁻¹ : GL (Fin n ⊕ Fin n) K) =
    (spLow C * spLev A * spUp B : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K)

lemma SiegelData.toData0 [Finite K] {g : GL (Fin n ⊕ Fin n) K} {C B : Matrix (Fin n) (Fin n) K}
    {A : GL (Fin n) K} (h : SiegelData g C B A) : SiegelData0 g C B A :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2⟩

end CFSG.LeanEval.Ore
