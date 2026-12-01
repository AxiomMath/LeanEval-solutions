module

public import LeanEval.Ore.Sporadic.M3B.L3B.L3Bres9NF5Reps
public import LeanEval.Ore.Sporadic.M3B.L3B.L3Bres9NF5Hy
public import LeanEval.Ore.Sporadic.M3B.L3B.L3Bres9NF5CovLin
public import LeanEval.Ore.Sporadic.M3B.L3B.L3Bres9NF5Cov3Dat

/-!
# `pair_cover_data`, leaf Cov3: cocycle table for the pair `(repA (kOf 3), repD 3)`
-/

@[expose] public section

set_option linter.unusedSectionVars false
set_option maxRecDepth 1000000

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M

open CFSG.Monster.Generated CFSG.Monster.Existence CFSG.AGLEmbedding.Norton.MON5_7 CFSG.Open
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThreeBNF CFSG.LeanEval.Ore.M3B
open scoped Matrix
open CFSG.LeanEval.Ore.M3B.N3 (Wg)

/-- The vacuity reduction: for `D = y1` the hypotheses force `e = 1`. -/
private theorem y1_exp_one3 (e : ℕ) (hDe : y1 ^ 2 ^ e = 1) (hy : y1 = 1 ∨ mfix (y1 ^ 2 ^ (e - 1)) = 8) :
    e = 1 := by
  obtain ⟨-, hy12, hy8⟩ := y1_props
  have hy1 : y1 ≠ 1 := fun h => by
    have := mfix_one''; rw [← h, hy8] at this; omega
  rcases e with _ | _ | m
  · exact absurd (by simpa using hDe) hy1
  · rfl
  · exfalso
    rcases hy with h | h
    · exact hy1 h
    · have : y1 ^ 2 ^ (m + 2 - 1) = 1 := by
        rw [show m + 2 - 1 = m + 1 by omega, pow_succ' 2 m, pow_mul, pow_two y1, hy12, one_pow]
      rw [this, mfix_one''] at h
      omega

/-- (data leaf Cov3; `BLUEPRINT-H9even.md` §7.6) for the representative pair `i = 3`: every
`(b3, b2)` with `PairHyp` is covered by an involution `T ∈ C(A) ∩ C(D)` with `mfix T ≠ 8`.
Reduction: `(b3, b2) ↦ b = b2 + b3 D` runs through a `10`-dimensional space; modulo `im(S-1)`
(`S = A D`) there are `3` classes (GAP: `tools/m3b_h9/cov3.g`), all covered by a single
rank-`8` involution `T`; the table is `decide`-checked in `L3Bres9NF5Cov3Dat`. -/
theorem pairReduced_rep3 (e : ℕ) : PairReduced (repA (kOf 3)) (repD 3) e := by
  intro b3 b2 hyp
  obtain ⟨-, -, -, -, -, hDe, hy, h3, h2, hc⟩ := hyp
  have hDeq : repD 3 = y1 := by simp [repD]
  have hAeq : repA (kOf 3) = Wg wA2 := by simp [repA, kOf]
  unfold PairConcl
  rw [hDeq] at hDe hy h2 hc ⊢
  have he : e = 1 := y1_exp_one3 e hDe hy
  subst he
  rw [hAeq] at h3 hc ⊢
  left
  -- certificate facts
  have hgens := CFSG.LeanEval.Ore.M3B.gen_mem_range
  have g1 : CFSG.LeanEval.Ore.M3B.gen1 ∈ rhoH0.range := hgens _ (by simp)
  have g2 : CFSG.LeanEval.Ore.M3B.gen2 ∈ rhoH0.range := hgens _ (by simp)
  have g3 : CFSG.LeanEval.Ore.M3B.gen3 ∈ rhoH0.range := hgens _ (by simp)
  obtain ⟨hlA, hlY, hcA, hcD, hS, hNL, hid3, hid2, -, hTl, -, -, -, -, hT, hTp, hCT, hrk⟩ :=
    Cov3.cov3_base
  have hAm : ((Wg wA2 : GL (Fin 12) (ZMod 3)) : Matrix (Fin 12) (Fin 12) (ZMod 3)) =
      N3.mkM 12 12 Cov3.Al0 := N3.cMat_inj (by rw [N3.cMat_Wg wA2 hlA, hcA])
  have hDm : ((y1 : GL (Fin 12) (ZMod 3)) : Matrix (Fin 12) (Fin 12) (ZMod 3)) =
      N3.mkM 12 12 Cov3.Dl0 := N3.cMat_inj (by unfold y1; rw [N3.cMat_Wg wY1 hlY, hcD])
  have hSm : (((Wg wA2 * y1 : GL (Fin 12) (ZMod 3))) : Matrix (Fin 12) (Fin 12) (ZMod 3)) =
      N3.mkM 12 12 Cov3.Sl0 := by rw [Units.val_mul, hAm, hDm, hS]
  refine pairCover_of_data (N3.mkM 1 12 Cov3.Cml0) (N3.mkM 12 1 Cov3.E3l0)
    (N3.mkM 12 1 Cov3.E2l0) (N3.mkM 12 12 Cov3.F3l0) (N3.mkM 12 12 Cov3.F2l0)
    (N3.mkM 12 12 Cov3.Q1l0) (N3.mkM 12 12 Cov3.Q2l0) (N3.mkM 12 12 Cov3.Q3l0) ?_ ?_ ?_ b3 b2
    h3 ?_ hc
  · rw [hSm, hAm, hDm, sq]; exact hid3
  · rw [hSm, hAm, hDm]; exact hid2
  · intro c
    obtain ⟨hlt, hdc⟩ := N3.enc_spec 1 c
    obtain ⟨hj, hv1, hv2⟩ := Cov3.cov3_rows _ (by have := hlt; norm_num at this; exact this)
    rw [hdc] at hv2
    have hj0 : Cov3.tab0.getD (N3.enc 1 c) 0 / 3 ^ 12 = 0 := by omega
    rw [hj0] at hv1 hv2
    obtain ⟨hlw, hcT, hT2, hT1, hTR⟩ := hT
    have hTg : ((Wg (Cov3.Twl0.getD 0 []) : GL (Fin 12) (ZMod 3)) :
        Matrix (Fin 12) (Fin 12) (ZMod 3)) = N3.mkM 12 12 (Cov3.Tls0.getD 0 []) :=
      N3.cMat_inj (by rw [N3.cMat_Wg _ hlw, hcT])
    refine ⟨Wg (Cov3.Twl0.getD 0 []), N3.Wg_mem _ g1 g2 g3 _, ?_, ?_,
      mfix_ne_eight_of_factor _ _ _ (by rw [hTg]; exact hrk), ?_,
      N3.vecOf (Cov3.tab0.getD (N3.enc 1 c) 0 % 3 ^ 12), ?_, ?_⟩
    · apply Units.ext; rw [Units.val_mul, hTg, hT2, Units.val_one]
    · intro e; apply hT1; rw [← hTg, e, Units.val_one]
    · apply Units.ext
      calc ((Wg (Cov3.Twl0.getD 0 []) * (Wg wA2 * y1) : GL (Fin 12) (ZMod 3)) :
            Matrix (Fin 12) (Fin 12) (ZMod 3))
          = ((Wg (Cov3.Twl0.getD 0 []) : GL (Fin 12) (ZMod 3)) : Matrix (Fin 12) (Fin 12) (ZMod 3)) *
            ((Wg wA2 * y1 : GL (Fin 12) (ZMod 3)) : Matrix (Fin 12) (Fin 12) (ZMod 3)) :=
            Units.val_mul _ _
        _ = N3.mkM 12 12 (Cov3.Tls0.getD 0 []) * N3.mkM 12 12 Cov3.Sl0 := by rw [hTg, hSm]
        _ = N3.mkM 12 12 Cov3.Sl0 * N3.mkM 12 12 (Cov3.Tls0.getD 0 []) := hTR
        _ = ((Wg wA2 * y1 : GL (Fin 12) (ZMod 3)) : Matrix (Fin 12) (Fin 12) (ZMod 3)) *
            ((Wg (Cov3.Twl0.getD 0 []) : GL (Fin 12) (ZMod 3)) : Matrix (Fin 12) (Fin 12) (ZMod 3)) := by
            rw [hTg, hSm]
        _ = _ := (Units.val_mul _ _).symm
    · rw [hTg, ← hTp]; exact hv1
    · rw [hTg, hSm, ← hNL, Matrix.vecMul_vecMul, ← hCT]; exact hv2
  · simpa [Finset.sum_range_succ] using h2

end CFSG.LeanEval.Ore.M
