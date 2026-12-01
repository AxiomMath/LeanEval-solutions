module

public import LeanEval.Ore.Sporadic.M3B.BridgeHolds
public import LeanEval.Ore.Sporadic.M3B.ConjW
public import LeanEval.Ore.Sporadic.M3B.IdHq.Main

/-!
# M3B P11 `hlift` inputs: `h · zH0 · h⁻¹ · zH0 ∈ QQ` for the three generator lifts

`h ∈ {tbb₂, tbb₁², tbb₁ · tbb₂ · tbb₁⁻¹}`.  `IdHq` (kd_run, mmgroup words) gives
`h' · zH0 = Q_h · zH0 · h'` for the native words, `Q_h = ∏ q_i^{v_i} · tbw^c`; `BridgeHolds` identifies the
native words with the corpus elements.  The statements are unconditional (they use `bridge_holds`).
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M3B

open CFSG.AGLEmbedding.Norton.MON5_7 CFSG.Monster.AxisCount CFSG.Monster.Generated
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThreeBNF
  CFSG.Applications.LeanEval.Ore.Sporadic.M3B CFSG.YGroups.Y443

set_option maxRecDepth 100000

theorem hq_of {h h' Qg : Gmat} (e : h' * zH0 = Qg * zH0 * h') (hh : h' = h) (hQ : Qg ∈ QQ) :
    h * zH0 * h⁻¹ * zH0 ∈ QQ := by
  subst hh
  have : h' * zH0 * h'⁻¹ = Qg * zH0 := by rw [e, mul_inv_cancel_right]
  rw [this, mul_assoc, zH0_sq, mul_one]
  exact hQ

/-- the `k`-th kd identity of `IdHq`, in `Gmat`: `gw hW * zH0 = gw Q * zH0 * gw hW` -/
theorem hq_ident (hW Q : List Native.Gen)
    (h : wordLin (zN ++ hW) = wordLin (hW ++ zN ++ Q)) :
    gw hW * zH0 = gw Q * zH0 * gw hW := by
  have h' : gw (zN ++ hW) = gw (hW ++ zN ++ Q) := Subtype.ext h
  rw [gw_append, gw_append, gw_append] at h'
  show gw hW * gw zN = gw Q * gw zN * gw hW
  rw [mul_assoc]
  exact h'

theorem hq_tbb2 : tbb₂ * zH0 * tbb₂⁻¹ * zH0 ∈ QQ := by
  obtain ⟨h0, -⟩ := IdHq.conjHq_eq
  refine hq_of (hq_ident hW_b2 Q_b2 h0) ?_ (gw_qWordOf_mem bridge_holds _ _)
  show gw b2N = tbb₂
  rw [← bridge_holds.b2]; simp only [tbb₂]

theorem hq_tbb1sq : (tbb₁ * tbb₁) * zH0 * (tbb₁ * tbb₁)⁻¹ * zH0 ∈ QQ := by
  obtain ⟨-, h1, -⟩ := IdHq.conjHq_eq
  refine hq_of (hq_ident hW_b1sq Q_b1sq h1) ?_ (gw_qWordOf_mem bridge_holds _ _)
  show gw (b1N ++ b1N) = tbb₁ * tbb₁
  rw [gw_append, ← bridge_holds.b1]; simp only [tbb₁]

theorem hq_tbb1b2b1i : (tbb₁ * tbb₂ * tbb₁⁻¹) * zH0 * (tbb₁ * tbb₂ * tbb₁⁻¹)⁻¹ * zH0 ∈ QQ := by
  obtain ⟨-, -, h2, -⟩ := IdHq.conjHq_eq
  refine hq_of (hq_ident hW_b3 Q_b3 h2) ?_ (gw_qWordOf_mem bridge_holds _ _)
  show gw (bi1N ++ b2N ++ b1N) = tbb₁ * tbb₂ * tbb₁⁻¹
  rw [gw_append, gw_append, gw_bi1N, ← bridge_holds.b1, ← bridge_holds.b2]; simp only [tbb₁, tbb₂, mul_assoc]

end CFSG.LeanEval.Ore.M3B
