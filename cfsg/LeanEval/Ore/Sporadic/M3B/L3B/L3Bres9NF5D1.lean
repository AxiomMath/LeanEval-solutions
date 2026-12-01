module

public import LeanEval.Ore.Sporadic.M3B.L3B.L3Bres9NF5Reps
public import LeanEval.Ore.Sporadic.M3B.L3B.L3Bres9NF5D1G0
public import LeanEval.Ore.Sporadic.M3B.L3B.L3Bres9NF5D1G1
public import LeanEval.Ore.Sporadic.M3B.L3B.L3Bres9NF5D1Dat2

/-!
# `pair_cover_data`, leaf D1: `D = 1` for the representatives `Wg (wRt 0)`, `Wg (wRt 1)`
-/

@[expose] public section

set_option linter.unusedSectionVars false

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M

open CFSG.Monster.Generated CFSG.Monster.Existence CFSG.AGLEmbedding.Norton.MON5_7 CFSG.Open
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThreeBNF CFSG.LeanEval.Ore.M3B
open scoped Matrix

open CFSG.LeanEval.Ore.M3B.N3

private theorem d1_gens : gen1 ∈ rhoH0.range ∧ gen2 ∈ rhoH0.range ∧ gen3 ∈ rhoH0.range := by
  rw [rhoH0_range]
  exact ⟨Subgroup.subset_closure (by simp), Subgroup.subset_closure (by simp),
    Subgroup.subset_closure (by simp)⟩

/-- (data leaf D1a; `BLUEPRINT-H9even.md` §7.3) `D = 1`, `A = R₀` of Jordan type `(6,0)`
(`Wg (wRt 0)`): for every `b3` with `b3 (1+A+A²) = 0` (`b2 = 0` is forced), either a cover `T`
(`T = -1` or `rk(T-1) = 8`, commuting with `A`) exists, or `q(b3) = 0` (`224` of the `729` classes
of `ker(A-1)²/im(A-1)` are not covered, all with `q = 0`; `tools/m3b_h9/h9g.log`). -/
theorem pairReduced_D1_t0 (e : ℕ) : PairReduced (Wg (wRt 0)) 1 e := by
  obtain ⟨h1, h2, h3⟩ := d1_gens
  have hAm : ((Wg (wRt 0) : GL (Fin 12) (ZMod 3)) : Mat) = mkM 12 12 Rl0 := by
    have hw : wRt 0 = wR0 := rfl
    obtain ⟨hw', hRc, -, -⟩ := D1.d1certA0
    rw [hw]
    exact cMat_inj (by rw [cMat_Wg wR0 hw', hRc])
  refine D1.pairReduced_D1_of (R := D1.d1R0) ?_ ?_ e
  · refine D1.coverR_of_cert (wR := wRt 0) h1 h2 h3 (R := D1.d1R0) ?_ D1.d1certA0 D1.d1T0 D1.d1rows0
    intro c w hq
    unfold D1.d1R0 at hq ⊢
    rw [hAm, D1.cubeQ_shift _ _ D1.d1hS D1.d1hZ]
    exact hq
  · intro b hb
    rw [hAm]
    exact ⟨D1.d1hN2, hb⟩

/-- (data leaf D1b) the same for `A = R₁ = Wg (wRt 1)`, Jordan type `(6,2)` (all `81` classes are
covered; the second alternative is not needed). -/
theorem pairReduced_D1_t1 (e : ℕ) : PairReduced (Wg (wRt 1)) 1 e := by
  obtain ⟨h1, h2, h3⟩ := d1_gens
  refine D1.pairReduced_D1_of (R := D1.d1R1) ?_ (fun b hb => hb.elim) e
  exact D1.coverR_of_cert (wR := wRt 1) h1 h2 h3 (R := D1.d1R1) (fun _ _ hq => hq.elim)
    D1.d1certA1 D1.d1T1 D1.d1rows1

/-- (small data leaf) the third representative `Wg (wRt 2)` is free: `rank ((A-1)²) = 4`. -/
theorem wRt2_rank :
    Matrix.rank ((((Wg (wRt 2) : GL (Fin 12) (ZMod 3)) : Matrix (Fin 12) (Fin 12) (ZMod 3)) - 1) ^ 2)
      = 4 := by
  obtain ⟨hw, hRc, -⟩ := cert2
  have hAm : ((Wg (wRt 2) : GL (Fin 12) (ZMod 3)) : Mat) = mkM 12 12 Rl2 := by
    have : wRt 2 = wR2 := rfl
    rw [this]
    exact cMat_inj (by rw [cMat_Wg wR2 hw, hRc])
  rw [hAm]
  exact D1.rank_eq_four_of _ _ _ _ _ D1.d1fac2 D1.d1rk2

end CFSG.LeanEval.Ore.M
