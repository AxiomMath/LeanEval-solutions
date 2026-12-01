module

public import LeanEval.Ore.Sporadic.M3B.L3B.L3Bres9NF5Reps
public import LeanEval.Ore.Sporadic.M3B.L3B.L3Bres9NF5Hy
public import LeanEval.Ore.Sporadic.M3B.L3B.L3Bres9NF5Cov1Dat
public import LeanEval.Ore.Sporadic.M3B.Rho

/-!
# `pair_cover_data`, leaf Cov1: cocycle table for the pair `(repA (kOf 1), repD 1)`
-/

@[expose] public section

set_option linter.unusedSectionVars false

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M

open CFSG.Monster.Generated CFSG.Monster.Existence CFSG.AGLEmbedding.Norton.MON5_7 CFSG.Open
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThreeBNF CFSG.LeanEval.Ore.M3B
open scoped Matrix
open CFSG.LeanEval.Ore.M3B.N3 (Wg)

/-- (data leaf Cov1; `BLUEPRINT-H9even.md` §7.6) for the representative pair `i = 1`: every
`(b3, b2)` with `PairHyp` is covered by an involution `T ∈ C(A) ∩ C(D)`, `T = -1` or `rk(T-1) = 8`,
or `(A-1)² = 0 ∧ q(b3) = 0`.  Reduction: `(b3, b2) ↦ b = b2 + b3 D` runs through the (finite)
solution space of `h3, h2, hc`; modulo `im(S-1)` (`S = A D`, covered by `T = -1`) finitely many
classes (GAP: `tools/m3b_h9/d2.g`), split into `decide`-checked modules. -/
theorem pairReduced_rep1 (e : ℕ) : PairReduced (repA (kOf 1)) (repD 1) e := by
  have hAeq : repA (kOf 1) = Wg cov1Data.wA := rfl
  have hDeq : repD 1 = Wg cov1Data.wD := rfl
  obtain ⟨-, hy2, hy8⟩ := y1_props
  have hm1 : mfix (1 : GL (Fin 12) (ZMod 3)) = 12 := by
    have := mfix_add_rank (1 : GL (Fin 12) (ZMod 3))
    simpa using this
  have hy1 : y1 ≠ 1 := fun h => by rw [h, hm1] at hy8; omega
  rintro b3 b2 ⟨-, -, -, -, -, hDe, hcase, h3, h2, hc⟩
  have hDy : repD 1 = y1 := rfl
  have hgens := CFSG.LeanEval.Ore.M3B.gen_mem_range
  have g1 : CFSG.LeanEval.Ore.M3B.gen1 ∈ rhoH0.range := hgens _ (by simp)
  have g2 : CFSG.LeanEval.Ore.M3B.gen2 ∈ rhoH0.range := hgens _ (by simp)
  have g3 : CFSG.LeanEval.Ore.M3B.gen3 ∈ rhoH0.range := hgens _ (by simp)
  have he : e = 1 := by
    rcases e with _ | _ | e
    · exfalso; apply hy1; simpa [hDy] using hDe
    · rfl
    · exfalso
      have hp : (repD 1) ^ 2 ^ (e + 1) = 1 := by
        rw [hDy, pow_succ', pow_mul, sq, hy2, one_pow]
      rcases hcase with h | h
      · exact hy1 (hDy ▸ h)
      · rw [show e + 1 + 1 - 1 = e + 1 by omega, hp, hm1] at h; omega
  subst he
  have h2' : b2 ᵥ* ((repD 1 : GL (Fin 12) (ZMod 3)) + 1 : Matrix (Fin 12) (Fin 12) (ZMod 3)) = 0 := by
    simpa [Finset.sum_range_succ, add_comm] using h2
  have hc' : b3 ᵥ* ((repD 1 : GL (Fin 12) (ZMod 3)) - 1 : Matrix (Fin 12) (Fin 12) (ZMod 3)) +
      b2 ᵥ* (1 - (repA (kOf 1) : GL (Fin 12) (ZMod 3)) : Matrix (Fin 12) (Fin 12) (ZMod 3)) = 0 := by
    rw [Matrix.vecMul_sub, Matrix.vecMul_sub, Matrix.vecMul_one, Matrix.vecMul_one]
    have : b3 ᵥ* (repD 1 : Matrix (Fin 12) (Fin 12) (ZMod 3)) - b3 + (b2 - b2 ᵥ* (repA (kOf 1) : Matrix (Fin 12) (Fin 12) (ZMod 3)))
      = (b3 ᵥ* (repD 1 : Matrix (Fin 12) (Fin 12) (ZMod 3)) + b2) - (b3 + b2 ᵥ* (repA (kOf 1) : Matrix (Fin 12) (Fin 12) (ZMod 3))) := by abel
    rw [this, hc, sub_self]
  exact pairConcl_of_cert cov1Data cov1Tab g1 g2 g3 cov1_base cov1_rows b3 b2 h3 h2' hc'

end CFSG.LeanEval.Ore.M
