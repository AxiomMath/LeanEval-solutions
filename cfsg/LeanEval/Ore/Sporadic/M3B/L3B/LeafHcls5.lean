module

public import LeanEval.Ore.Sporadic.M3B.L3B.CgL3BInst
public import LeanEval.Ore.Sporadic.M3B.P16S.Hcls5Main
public import LeanEval.Ore.Sporadic.M3B.P16.Rat
public import LeanEval.Ore.Sporadic.M3B.Syl.HcFinal

/-!
# M-3B leaf `leaf_Hcls5`

`Hcls5` (`L3B/X9Inst.lean`).
-/

@[expose] public section

set_option linter.unusedSectionVars false

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M

open CFSG.Monster.Generated CFSG.Monster.Existence CFSG.AGLEmbedding.Norton.MON5_7 CFSG.Open

open CFSG.LeanEval.Ore.M3B CFSG.LeanEval.Ore.M3B.H5 Matrix

/-- A matrix with a left inverse has trivial kernel. -/
theorem ker_toLin'_bot_of_left_inv (B N : Matrix (Fin 12) (Fin 12) (ZMod 3)) (h : N * B = 1) :
    LinearMap.ker (Matrix.toLin' B) = ⊥ := by
  rw [LinearMap.ker_eq_bot']
  intro v hv
  have h1 : B *ᵥ v = 0 := hv
  calc v = (N * B) *ᵥ v := by rw [h, Matrix.one_mulVec]
    _ = N *ᵥ (B *ᵥ v) := by rw [Matrix.mulVec_mulVec]
    _ = 0 := by rw [h1, Matrix.mulVec_zero]

/-- The order-5 element `S2` has no fixed vector (`mfix = 0`), by a kernel-checked left inverse of
`S2 - 1`. -/
theorem mfix_S2 : mfix S2 = 0 := by
  rw [mfix_eq_finrank_ker', cS2]
  have hN : (!![2, 2, 2, 1, 0, 2, 1, 2, 2, 2, 1, 2; 2, 0, 2, 0, 0, 0, 0, 1, 0, 0, 0, 0; 1, 2, 1, 2, 1, 2, 0, 0, 0, 1, 2, 0; 1, 2, 0, 1, 2, 0, 2, 1, 2, 2, 2, 0; 1, 2, 0, 1, 1, 0, 1, 2, 1, 0, 2, 2; 0, 0, 2, 0, 0, 0, 1, 1, 1, 0, 1, 1; 2, 1, 1, 0, 2, 1, 2, 2, 0, 1, 0, 2; 2, 2, 2, 2, 0, 1, 1, 0, 0, 1, 1, 1; 1, 2, 1, 2, 2, 1, 0, 0, 2, 1, 2, 0; 2, 0, 0, 0, 1, 0, 0, 2, 2, 1, 2, 1; 2, 2, 0, 0, 1, 0, 1, 1, 0, 2, 1, 1; 0, 2, 2, 2, 2, 2, 2, 0, 2, 0, 0, 1] : Matrix (Fin 12) (Fin 12) (ZMod 3)) * (MS2 - 1 : Matrix (Fin 12) (Fin 12) (ZMod 3)) = 1 := by
    decide +kernel
  have : LinearMap.ker (Matrix.toLin' (MS2 - 1 : Matrix (Fin 12) (Fin 12) (ZMod 3))) = ⊥ :=
    ker_toLin'_bot_of_left_inv _ _ hN
  rw [this]
  exact finrank_bot (ZMod 3) (Fin 12 → ZMod 3)

/-- The order-5 element `S1` has `mfix = 4`. -/
theorem mfix_S1 : mfix S1 = 4 := by
  rw [mfix_eq_finrank_ker', cS1, MS1_eq_aMat]
  exact fixdim_a

/-- `Hcls5` (`L3B/X9Inst.lean`): order-5 elements of `ρ(H0)` have `mfix = 0` or are conjugate to
`ρ(aBr)`, from the cover `cover5` by `S1 = ρ(aBr)` and `S2`. -/
theorem leaf_Hcls5 :
    Hcls5 := by
  intro A hA hord
  rcases cover5 hA hord with ⟨K, hK, hKz⟩ | ⟨K, hK, hKz⟩
  · right
    have hA' : A = K⁻¹ * S1 * K⁻¹⁻¹ := by rw [← hKz]; group
    have hS : rhoH0 aBr = S1 := by
      apply Units.ext
      rw [show rhoH0 aBr = aR bridge_holds from rfl, coe_aR, H5_aR_eq (aR := S1) (by
        rw [cS1, MS1_eq_aMat])] 
      rw [cS1, MS1_eq_aMat]
    refine ⟨?_, K⁻¹, Subgroup.inv_mem _ hK, by rw [hS]; exact hA'⟩
    rw [hA', mfix_conj, mfix_S1]
  · left
    have hA' : A = K⁻¹ * S2 * K⁻¹⁻¹ := by rw [← hKz]; group
    rw [hA', mfix_conj, mfix_S2]

end CFSG.LeanEval.Ore.M
