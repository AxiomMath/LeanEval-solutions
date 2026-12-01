module

public import LeanEval.Ore.Lie.TwistedE6.G.SU6Wedge
public import LeanEval.Ore.Lie.TwistedE6.G.RoutePA2Data

/-!
# `V₂₇ | A₅` as `6* ⊕ Λ²(6) ⊕ 6*` (the `SU₆` embedding into `²E₆`): labelling of the 27 weights

The `A₅` on the `E₆` nodes `5, 4, 3, 2, 0` (chain order; `ρ` reverses it).  `su6Code x` is the
position of the weight `x` in the block order `[6* (A), Λ² (15), 6* (B)]`
(`e_r^*` : `r`, pair number `n` : `6 + n`, `e_r^*` of the second copy: `21 + r`), found numerically
(`numerics/2e6/su6data.py`) from the weights and checked there against `sRefl` and `wt`.
-/

public section

namespace CFSG.LeanEval.Ore.TwistedE6Core

open CFSG.LieType.Steinberg.Minuscule CFSG.Blueprint.Chevalley

local instance : NeZero e6Data.d := ⟨by decide +kernel⟩

@[expose] def su6Code : List ℕ :=
  [5, 4, 3, 2, 6, 1, 7, 0, 8, 11, 9, 12, 10, 13, 15, 14, 16, 17, 18, 19, 26, 25, 20, 24, 23, 22, 21]

/-- the E₆ nodes of the chain positions `0..4` of the `A₅` -/
@[expose] def su6Node (i : Fin 5) : Fin (Tag.rank .E6) :=
  ![(5 : Fin 6), 4, 3, 2, 0] i

@[expose] def su6Lab (x : Fin e6Data.d) : Fin 27 :=
  ⟨su6Code.getD x 0 % 27, Nat.mod_lt _ (by norm_num)⟩

theorem su6Lab_bij : Function.Bijective su6Lab := by decide +kernel

/-- weights ↔ block positions -/
@[expose] noncomputable def su6LabE : Fin e6Data.d ≃ Fin 27 := Equiv.ofBijective su6Lab su6Lab_bij

/-- block positions ↔ `6 ⊕ 15 ⊕ 6` -/
@[expose] def su6Blk : Fin 6 ⊕ (Fin 15 ⊕ Fin 6) ≃ Fin 27 :=
  (Equiv.sumCongr (Equiv.refl (Fin 6)) finSumFinEquiv).trans finSumFinEquiv

/-- weights ↔ `6 ⊕ 15 ⊕ 6` -/
@[expose] noncomputable def su6E : Fin e6Data.d ≃ Fin 6 ⊕ (Fin 15 ⊕ Fin 6) :=
  su6LabE.trans su6Blk.symm

end CFSG.LeanEval.Ore.TwistedE6Core
