module

public import LeanEval.Ore.Sporadic.M3B.L3B.L3Bres9Free
public import LeanEval.Ore.Sporadic.M3B.L3B.L3Bres9NF

public import LeanEval.Ore.Sporadic.M3B.L3B.Assemble
public import LeanEval.Ore.Sporadic.M3B.L3B.X9Inst
public import LeanEval.Ore.Sporadic.M3B.L3B.LeafH9nonfree
public import LeanEval.Ore.Sporadic.M3B.MainIn
public import LeanEval.Ore.Sporadic.M3B.Leaf.Hlift
public import LeanEval.Ore.Sporadic.M3B.Leaf.HP13
public import LeanEval.Ore.Sporadic.M3B.Leaf.HHxGe
public import LeanEval.Ore.Sporadic.M3B.Leaf.HRat

/-!
# `L3Bres9`, order-`9` case of the residual (task; `BLUEPRINT-H9even.md` §5)

`l3bres9` is derived from the affine picture: for `g = g₃ g₂ ∈ H0` it suffices to find
`T ∈ ρ(H0)` (`CoverDatum g`): an involution `≠ 1` with `mfix T ≠ 8` (so `-1` or `rk (T-1) = 8`, i.e.
the lift is `2B`) commuting with `ρ g`, and `v` with `v (T+1) = 0`, `b (T-1) = v (ρ g - 1)`,
`b = coord (z⁻¹ g⁻¹ z g)`.  Then `exists_invol_lift_comm` + `h9_core_T` give the involution.
The existence of `(T, v)` is the free case (`T = -1`, a cohomology vanishing) and the non-free
case (finite data + splitting `Ã³ = 1`).
-/

@[expose] public section

set_option linter.unusedSectionVars false

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M

open CFSG.Monster.Generated CFSG.Monster.Existence CFSG.AGLEmbedding.Norton.MON5_7 CFSG.Open
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThreeBNF CFSG.LeanEval.Ore.M3B
open scoped Matrix

-- raised heartbeat budget: elaboration of large literal certificate data / big `simp`/`decide` normalisation
set_option maxHeartbeats 1000000 in
/-- The `MainIn` hypotheses package for the bridge, assembled from the leaves `hlift, hP13, hHx_ge,
hrat`. -/
theorem mainIn_holds' : M3B.MainIn M3B.bridge_holds :=
  M3B.mainIn_of M3B.leaf_hlift M3B.leaf_hP13 M3B.leaf_hHx_ge M3B.leaf_hrat

-- raised heartbeat budget: elaboration of large literal certificate data / big `simp`/`decide` normalisation
set_option maxHeartbeats 1000000 in
/-- **`L3Bres9`**: from the cover datum, `exists_invol_lift_comm`, `h9_core_T`, `h2B_of`. -/
theorem l3bres9 : L3Bres9 := by
  intro g₃ g₂ h3 h2 hc hbw ho hb
  haveI : Finite Gmat := CFSG.Monster.Generated.finite_Gmat
  have hI := mainIn_holds'
  have hker := hI.hker
  set G3 : H0 := ⟨g₃, h3⟩
  set G2 : H0 := ⟨g₂, h2⟩
  have hG3 : orderOf G3 = 9 := by rw [Subgroup.orderOf_mk]; exact ho
  have hcH : G3 * G2 = G2 * G3 := Subtype.ext hc
  obtain ⟨b, hb⟩ := hb
  have hG2 : ∃ a : ℕ, orderOf G2 = 2 ^ a := ⟨b, by rw [Subgroup.orderOf_mk]; exact hb⟩
  by_cases hdir : TwoPartDirect G2
  · exact exists_2B_of_direct hI G3 G2 hcH hdir
  have hcov : CoverDatum (G3 * G2) := by
    by_cases hFJ : FreeJordan G3
    · exact cover_free hker G3 G2 hcH hbw hG3 hG2 hFJ
    · exact cover_nonfree hker G3 G2 hcH hbw hG3 hG2 hFJ hdir
  obtain ⟨T, hTr, hT2, hT1, hTm, hTc, v, hv1, hv2⟩ := hcov
  obtain ⟨t, hto, htρ, htz⟩ := exists_invol_lift_comm hker T hTr hT2 hT1
  obtain ⟨x, hxo, hxρ, hxc⟩ := h9_core_T hker t (G3 * G2) hto htz (by rw [htρ]; exact hT1)
    (by rw [htρ]; exact hTc) v (by rw [htρ]; exact hv1) (by rw [htρ]; exact hv2)
  refine ⟨x, h2B_of hI x hxo (by rw [hxρ, htρ]; exact hTm), ?_⟩
  exact congrArg Subtype.val hxc

end CFSG.LeanEval.Ore.M
