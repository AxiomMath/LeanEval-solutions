module

public import LeanEval.Ore.Sporadic.M3B.L3B.L3Bres9NF5Reps
public import LeanEval.Ore.Sporadic.M3B.L3B.DredK0
public import LeanEval.Ore.Sporadic.M3B.L3B.DredK1
public import LeanEval.Ore.Sporadic.M3B.L3B.DredK2
public import LeanEval.Ore.Sporadic.M3B.L3B.DredK3

/-!
# `pair_cover_data`, leaf Dred: `C(repA k)`-classes of residual `D`
-/

@[expose] public section

set_option linter.unusedSectionVars false

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M

open CFSG.Monster.Generated CFSG.Monster.Existence CFSG.AGLEmbedding.Norton.MON5_7 CFSG.Open
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThreeBNF CFSG.LeanEval.Ore.M3B
open scoped Matrix

/-- (data leaf Dred; `BLUEPRINT-H9even.md` §7.5) **classification of the residual `2`-elements.**
`K_k = C_{ρ(H0)}(repA k) ∩ C(y1)` has order `864, 6912, 2592, 2592` (`k = 0..3`, after the
reordering fixed in `L3Bres9NF5Reps.lean`).  Every `2`-element `D ≠ 1` of `K_k` with
`D^(2^(e-1)) = y1` is `K_k`-conjugate to one of the `5` representatives `repD i` (`kOf i = k`);
the `K_k`-classes are `1, 2, 1, 1`.  Certificate: Sylow `2`-subgroup `S_k` of `K_k` (order `2^5`,
`2^8`, `2^5`, `2^5`; upper bound `|K_k| ≤ |H| / |A_k^H|` from `|H| ≤ 2^14·3^4·5`
(`card_cent_rho_uH0_le`) and `|A_k^H| ≥ 7680, 960, 2560, 2560` explicit distinct conjugates), then a
`decide` table of `S_k`-class conjugators.

Formalised (w7's tree certificates, `DredFw`/`DredAsm2.dred_of_cert`): for each `k`, the `H`-orbit of
`repA k` (`N1` conjugates) bounds `|K_k| ≤ |H| / N1`, a tree of `N2` distinct elements of `K_k` then lists all
of `K_k`, and a table conjugates every listed residual `D` to `repD i` (`DredK<k>.lean`). -/
theorem exists_conj_repD (k : ℕ) (hk : k < 4) (D : GL (Fin 12) (ZMod 3)) (hD : D ∈ rhoH0.range)
    (hDA : D * repA k = repA k * D) (e : ℕ) (hDe : D ^ 2 ^ e = 1) (hy : D ^ 2 ^ (e - 1) = y1)
    (hD1 : D ≠ 1) :
    ∃ c ∈ rhoH0.range, c * repA k = repA k * c ∧
      ∃ i < 5, kOf i = k ∧ c * D * c⁻¹ = repD i := by
  interval_cases k
  · exact dred_k0 D hD hDA e hDe hy hD1
  · exact dred_k1 D hD hDA e hDe hy hD1
  · exact dred_k2 D hD hDA e hDe hy hD1
  · exact dred_k3 D hD hDA e hDe hy hD1

end CFSG.LeanEval.Ore.M
