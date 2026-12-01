module

public import LeanEval.Ore.Sporadic.M3B.Cw.CwChain
public import LeanEval.Ore.Sporadic.M3B.FixIn5

/-!
# M3B P14: the leaf `hCw`, `6635520 ≤ |C_R(ρ wH0)|`

`C_R(ρ wH0) ⊇ ⟨2 words⟩` and the chain bound of `CwChain`.
-/

@[expose] public section

-- kernel-checked certificate check by `decide`/`simp` over large literal matrix data; default budget too small.
set_option maxHeartbeats 1000000
set_option maxRecDepth 100000

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M3B

open Matrix CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThreeBNF CFSG.AGLEmbedding.Norton.MON5_7
  CFSG.Monster.Generated CFSG.Monster.B.Pinned CFSG.LeanEval.Ore.Sporadic

attribute [local irreducible] wMat

/-- the word `(gen1 gen2 gen2)^10` -/
def wWord : List ℕ := List.flatten (List.replicate 10 [0, 2, 2])

private theorem evalW_rep_cw (g : ℕ → GL (Fin 12) (ZMod 3)) (w : List ℕ) :
    ∀ n : ℕ, evalW g (List.flatten (List.replicate n w)) = evalW g w ^ n
  | 0 => by simp [evalW_nil]
  | n + 1 => by
    rw [List.replicate_succ, List.flatten_cons, evalW_append, evalW_rep_cw g w n, pow_succ']

theorem bounds_wWord : ∀ c ∈ wWord, c / 2 < 3 := by decide +kernel

theorem evalW_wWord_val : ((evalW g0 wWord : GL (Fin 12) (ZMod 3)) : Matrix (Fin 12) (Fin 12) (ZMod 3)) = wMat := by
  have h : evalW g0 [0, 2, 2] = gen1 * gen2 * gen2 := by
    simp [evalW_cons, evalW_nil, g0_0, g0_1, mul_assoc]
  rw [wWord, evalW_rep_cw, h, Units.val_pow_eq_pow_val]
  have hY : (tbYU : Matrix (Fin 12) (Fin 12) (ZMod 3)) = tbYMat := rfl
  have hX : (tbXU : Matrix (Fin 12) (Fin 12) (ZMod 3)) = tbXMat := rfl
  have h4 : tbXMat ^ 2 * tbXMat ^ 2 = tbXMat ^ 4 := by rw [← pow_add]
  simp only [Units.val_mul, gen1, gen2, Units.val_pow_eq_pow_val, hY, hX]
  rw [wMat, mul_assoc, h4]

theorem rho_wH0_eq (hB : Bridge) : rhoH0 ⟨wH0, wH0_mem hB⟩ = evalW g0 wWord :=
  Units.ext (by rw [rhoH0_apply _ (wH0_memL hB), coe_rhoL, actMat_wH0 hB, evalW_wWord_val])

theorem wlC0_comm : ∀ l < 2, evalW g0 (wlC0.getD l []) * evalW g0 wWord = evalW g0 wWord * evalW g0 (wlC0.getD l []) := by
  intro l hl
  rw [← evalW_append, ← evalW_append]
  interval_cases l
  · exact wordEq_spec _ _ (by decide +kernel)
  · exact wordEq_spec _ _ (by decide +kernel)

theorem hCw_holds (hB : Bridge) : 6635520 ≤ Nat.card ↥(Subgroup.centralizer
    ({rhoH0 ⟨wH0, wH0_mem hB⟩} : Set (GL (Fin 12) (ZMod 3))) ⊓ rhoH0.range) := by
  have hle : WS wlC0 ≤ Subgroup.centralizer
      ({rhoH0 ⟨wH0, wH0_mem hB⟩} : Set (GL (Fin 12) (ZMod 3))) ⊓ rhoH0.range := by
    refine le_inf ?_ ?_
    · refine (Subgroup.closure_le _).2 ?_
      rintro _ ⟨l, hl, rfl⟩
      rw [SetLike.mem_coe, Subgroup.mem_centralizer_iff]
      intro h hh
      rw [Set.mem_singleton_iff.1 hh, rho_wH0_eq hB]
      exact (wlC0_comm l (by simpa [wlC0_len] using hl)).symm
    · rw [← Kof_g0]
      exact WS_le_range wlC0 hwC0
  exact le_trans cw_chain_lb (Subgroup.card_le_of_le hle)

end CFSG.LeanEval.Ore.M3B
