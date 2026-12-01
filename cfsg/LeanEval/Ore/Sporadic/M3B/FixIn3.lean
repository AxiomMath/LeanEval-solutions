module

public import LeanEval.Ore.Sporadic.M3B.FixDataT
public import LeanEval.Ore.Sporadic.M3B.FixZWIn
public import LeanEval.Ore.Sporadic.M3B.L3B.CentQ

/-!
# M3B P14: `|C_Q(wH0)| ≥ 3^5`

The involution `wH0` acts on `Q/Z = 𝔽₃¹²` by `wMat` (row vectors), with a 4-dimensional fixed space.  Every lift of
a fixed vector is fixed by `wH0`: if `w⁻¹ q w = q t^k` then, as `w² = 1` and `w` commutes with `t = tbw`,
`t^{2k} = 1`, hence `t^k = 1`.  So the map `coord : C_Q(w) → 𝔽₃¹²` has image the fixed space and kernel `⟨t⟩`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

-- kernel-checked certificate check by `decide`/`simp` over large literal matrix data; default budget too small.
set_option maxHeartbeats 1000000
set_option maxRecDepth 100000

namespace CFSG.LeanEval.Ore.M3B

open Module Matrix CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThreeBNF CFSG.AGLEmbedding.Norton.MON5_7
  CFSG.Monster.Generated CFSG.Monster.B.Pinned

attribute [local irreducible] wMat

theorem mem_ker_wT (v : Fin 12 → ZMod 3) :
    v ∈ LinearMap.ker (Matrix.toLin' (wMat.transpose - 1 : Matrix (Fin 12) (Fin 12) (ZMod 3))) ↔
      v ᵥ* wMat = v := by
  rw [LinearMap.mem_ker, Matrix.toLin'_apply, Matrix.sub_mulVec, Matrix.one_mulVec,
    Matrix.mulVec_transpose, sub_eq_zero]

theorem card_rowfix_wMat : Nat.card {v : Fin 12 → ZMod 3 // v ᵥ* wMat = v} = 3 ^ 4 := by
  have e : {v : Fin 12 → ZMod 3 // v ᵥ* wMat = v} ≃
      LinearMap.ker (Matrix.toLin' (wMat.transpose - 1 : Matrix (Fin 12) (Fin 12) (ZMod 3))) :=
    { toFun := fun v => ⟨v.1, (mem_ker_wT v.1).2 v.2⟩
      invFun := fun v => ⟨v.1, (mem_ker_wT v.1).1 v.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e]
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  letI : Fintype (LinearMap.ker (Matrix.toLin' (wMat.transpose - 1 : Matrix (Fin 12) (Fin 12) (ZMod 3)))) :=
    Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod 3), fixdim_wT, ZMod.card]

end CFSG.LeanEval.Ore.M3B
