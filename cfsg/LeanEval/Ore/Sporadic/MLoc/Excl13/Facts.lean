module

public import CFSG.HardMathSupport.Timmesfeld.SporadicBalance.MonsterThirteenLocal
public import LeanEval.Ore.Sporadic.MLoc.ExclPrimes
public import CFSG.HardMathSupport.Timmesfeld.SporadicBalance.MonsterThirteenFinal
public import CFSG.LocalAnalysis.AGLEmbedding.Norton.MON5_7.WordCheck

/-!
# Every element of order 13 of `M` commutes with an involution

By `census_thirteen`, an element `y` of order 13 is conjugate to a power of `genD13W1` (13A) or of
`thirteenX` (13B).  For 13A the involution is the 2B element `xGmat` (`c_mem_cent`: `genD13W1 ∈ C(xGmat)`); for 13B it is `j1W`
(`thirteen_a_facts`).
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M

open CFSG.Monster.Generated (Gmat)
open CFSG.AGLEmbedding.Norton.MON5_7 CFSG.AGLEmbedding.Norton.GenD13 CFSG.AGLEmbedding.Norton.MON11_13
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.MonsterThirteen
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.MonsterThirteenLocal CFSG.Monster.Existence

/-- If `m y m⁻¹ = c` and `w0` commutes with `c`, then the conjugate `m⁻¹ w0 m` commutes with `y`. -/
theorem conj_comm_involution {y c w0 m : Gmat} (h : m * y * m⁻¹ = c) (hc : w0 * c = c * w0) :
    (m⁻¹ * w0 * m) * y = y * (m⁻¹ * w0 * m) := by
  have hy : y = m⁻¹ * c * m := by rw [← h]; group
  rw [hy]
  calc m⁻¹ * w0 * m * (m⁻¹ * c * m) = m⁻¹ * (w0 * c) * m := by group
    _ = m⁻¹ * (c * w0) * m := by rw [hc]
    _ = m⁻¹ * c * m * (m⁻¹ * w0 * m) := by group

/-- Every element of order 13 of `Gmat` commutes with an involution. -/
theorem exists_involution_comm_of_order13 {y : Gmat} (hy : orderOf y = 13) :
    ∃ w : Gmat, orderOf w = 2 ∧ w * y = y * w := by
  obtain ⟨m, k, hk, h | h⟩ := census_thirteen y hy
  · have hx : gw genD13W1 * xGmat = xGmat * gw genD13W1 :=
      Subgroup.mem_centralizer_singleton_iff.1 c_mem_cent
    have hc : xGmat * gw genD13W1 ^ k = gw genD13W1 ^ k * xGmat :=
      ((Commute.pow_right (show Commute xGmat (gw genD13W1) from hx.symm) k)).eq
    refine ⟨m⁻¹ * xGmat * m, ?_, conj_comm_involution h hc⟩
    have := orderOf_injective (MulAut.conj m⁻¹).toMonoidHom (MulAut.conj m⁻¹).injective xGmat
    simpa [MulAut.conj_apply, orderOf_xGmat] using this
  · obtain ⟨h1, -, -, hcomm, -, -, -, -, hne, -⟩ := thirteen_a_facts
    have hc : gw j1W * gw thirteenX ^ k = gw thirteenX ^ k * gw j1W :=
      ((Commute.pow_right (show Commute (gw j1W) (gw thirteenX) from hcomm) k)).eq
    refine ⟨m⁻¹ * gw j1W * m, ?_, conj_comm_involution h hc⟩
    have hj : orderOf (gw j1W) = 2 := orderOf_eq_prime (by simpa [sq] using h1) hne
    have := orderOf_injective (MulAut.conj m⁻¹).toMonoidHom (MulAut.conj m⁻¹).injective
      (gw j1W)
    simpa [MulAut.conj_apply, hj] using this

end CFSG.LeanEval.Ore.M
