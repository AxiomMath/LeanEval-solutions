module

public import LeanEval.Ore.Sporadic.BD.B3BP.Conj
public import LeanEval.Ore.Sporadic.B.SlpB3S9.S9Fact
public import LeanEval.Ore.Sporadic.B3B.H4Words

/-!
# B-3B: the order-9 lift (piece `S9`)

Lifts `⟨0, A9⟩` along the word `A9W` to the explicit element `s9B` of order 9, proving `S9Stmt D0`.
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.BD.B3B

open CFSG.LeanEval.Ore.B3B CFSG.Blueprint.NativeSporadic

set_option maxRecDepth 100000

/-- `mlet` as a function of the vectors only -/
@[expose] def mletV (v : Fin 2 → V) : ℕ → Mod
  | 0 => ⟨v 0, gL0⟩
  | 1 => ⟨v 1, gL1⟩
  | 2 => (⟨v 0, gL0⟩ : Mod)⁻¹
  | _ => (⟨v 1, gL1⟩ : Mod)⁻¹

/-- The vector component of the word product for `A9W`. -/
theorem wM_u_A9 : (0 : V) - ((A9W.map (mletV CFSG.LeanEval.Ore.SlpB3.vB)).prod).u =
    ![2, 0, 0, 0, 2, 1, 0, 2] := by
  decide +kernel

open CFSG.LeanEval.Ore.SlpB3 CFSG.LeanEval.Ore.B3B in
/-- the lift of `⟨0, A9⟩` along the word `A9W` is the explicit element `s9B` -/
theorem liftE_A9 : H3a.liftE D0 ⟨0, A9⟩ A9W = s9B := by
  have hv : (0 : V) - (H3a.wM D0 A9W).u = ![2, 0, 0, 0, 2, 1, 0, 2] := by
    have : H3a.wM D0 A9W = (A9W.map (mletV CFSG.LeanEval.Ore.SlpB3.vB)).prod := by
      unfold H3a.wM
      congr 1
    rw [this]; exact wM_u_A9
  have e : D0.φ ⟨![2, 0, 0, 0, 2, 1, 0, 2], 0⟩ = _ :=
    conjDataOfRel_phi_apply tB xB mB vB tB3 tB1 x3_all xt_all xx_all mt_all conj_all
      ⟨![2, 0, 0, 0, 2, 1, 0, 2], 0⟩
  unfold H3a.liftE
  show D0.φ ⟨(0 : V) - (H3a.wM D0 A9W).u, 0⟩ * H3a.wG D0 A9W = s9B
  rw [hv, e]
  have hn : D0.n = mB := rfl
  simp [s9B, H3a.wG, A9W, H3a.nlet, hn, mB, xB, qC]
  have h2 : ZMod.val (2 : ZMod 3) = 2 := rfl
  have h1 : ZMod.val (1 : ZMod 3) = 1 := rfl
  have h4 : ZMod.val ((2 * 2 : ZMod 3)) = 1 := rfl
  simp only [h2, h1, h4, pow_one, mul_assoc]

/-- B-3B piece `S9Stmt` for the data `D0` (`BD/B3BP/Conj.lean`) -/
theorem S9_D0 : S9Stmt D0 := by
  refine ⟨⟨H3a.liftE D0 ⟨0, A9⟩ A9W, H3a.acts_liftE D0 rfl, ?_⟩⟩
  rw [liftE_A9]; exact CFSG.LeanEval.Ore.SlpB3.s9B_pow9

end CFSG.LeanEval.Ore.BD.B3B
