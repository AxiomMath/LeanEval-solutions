module

public import LeanEval.Ore.Sporadic.M3B.L3B.L3Bres9NF5Cov2Chk
public import LeanEval.Ore.Sporadic.M3B.L3B.L3Bres9NF5Cov2ChkT

/-!
# `pair_cover_data`, leaf Cov2: cocycle table for the pair `(repA (kOf 2), repD 2)`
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

/-- (data leaf Cov2; `BLUEPRINT-H9even.md` §7.6) for the representative pair `i = 2`: every
`(b3, b2)` with `PairHyp` is covered by an involution `T ∈ C(A) ∩ C(D)`, `T = -1` or `rk(T-1) = 8`,
or `(A-1)² = 0 ∧ q(b3) = 0`.  Reduction: `(b3, b2) ↦ b = b2 + b3 D` runs through the (finite)
solution space of `h3, h2, hc`; modulo `im(S-1)` (`S = A D`, covered by `T = -1`) finitely many
classes (GAP: `tools/m3b_h9/d2.g`), split into `decide`-checked modules. -/
theorem pairReduced_rep2 (e : ℕ) : PairReduced (repA (kOf 2)) (repD 2) e := by
  have hA : repA (kOf 2) = Wg wA1 := by simp [repA, kOf]
  have hD : repD 2 = Wg wD4 := by simp [repD]
  rw [hA, hD]
  have hDm : ((Wg wD4 : GL (Fin 12) (ZMod 3)) : Matrix (Fin 12) (Fin 12) (ZMod 3)) =
      mkM 12 12 c2D := cMat_inj (by rw [cMat_Wg wD4 c2_letD, c2_hDc])
  have hD1 : Wg wD4 ≠ 1 := fun h => c2_D1 (by rw [← hDm, h, Units.val_one])
  have hD2 : Wg wD4 ^ 2 ≠ 1 := fun h => c2_D2 (by
    have := congrArg Units.val h
    rwa [Units.val_pow_eq_pow_val, hDm, pow_two, Units.val_one] at this)
  have hD4 : Wg wD4 ^ 4 = 1 := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, hDm, Units.val_one]
    simpa [pow_succ] using c2_D4
  have main : PairReduced (Wg wA1) (Wg wD4) 2 :=
    pairReduced_two_of_cert (Twl := c2Twl) (Tls := c2Tls) (Zls := c2Zls) (Wls := c2Wls)
      (tabj := c2tabj) (tabv := c2tabv) c2_letA c2_hAc c2_letD c2_hDc c2_M c2_T c2_rows c2_D4
  match e with
  | 0 =>
    intro b3 b2 hyp
    unfold PairHyp at hyp
    obtain ⟨-, -, -, -, -, h6, -⟩ := hyp
    exact absurd (by simpa using h6) hD1
  | 1 =>
    intro b3 b2 hyp
    unfold PairHyp at hyp
    obtain ⟨-, -, -, -, -, h6, -⟩ := hyp
    exact absurd (by simpa using h6) hD2
  | 2 => exact main
  | k + 3 =>
    intro b3 b2 hyp
    unfold PairHyp at hyp
    obtain ⟨-, -, -, -, -, -, h7, -⟩ := hyp
    have h1 : Wg wD4 ^ 2 ^ (k + 3 - 1) = 1 := by
      have : 2 ^ (k + 3 - 1) = 4 * 2 ^ k := by
        rw [show k + 3 - 1 = k + 2 by omega, pow_add]; ring
      rw [this, pow_mul, hD4, one_pow]
    rw [h1] at h7
    rcases h7 with h7 | h7
    · exact absurd h7 hD1
    · have := mfix_one_gen
      omega

end CFSG.LeanEval.Ore.M
