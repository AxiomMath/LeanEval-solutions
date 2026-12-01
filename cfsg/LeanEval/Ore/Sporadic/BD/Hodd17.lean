module

public import LeanEval.Ore.Sporadic.BD.Inputs
public import LeanEval.Ore.Sporadic.B.Slp17.Fact
public import LeanEval.Ore.Sporadic.B.Primes.H17
public import LeanEval.Ore.Sporadic.B.Primes.P1323

/-!
# Baby Monster: `HOdd 17` for the concrete 17A element `Slp17.tB`

From the kernel-checked `Slp17.B17_data` and `B17_card_centralizer_le` via `h17_cover`.
-/

public section

set_option maxRecDepth 100000

namespace CFSG.LeanEval.Ore.BD

open CFSG.Blueprint.NativeSporadic CFSG.HardMathSupport.Dickson.BMRows
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance CFSG.Monster.B.Pinned

/-- `HOdd 17 {t, t⁻¹}` for the concrete element `t = Slp17.tB` of order 17. -/
theorem hodd_17' : HOdd 17 {Slp17.tB, Slp17.tB⁻¹} := by
  haveI : Finite B := CFSG.Monster.B.Pinned.finite_B
  obtain ⟨ht, hx, h1, h2, h12, n1, n2, n12, ht1, ht2, hx1, hx2, w0, w1, w2⟩ := Slp17.B17_data
  exact fun t' h' _ => h17_cover ht hx h1 h2 h12 n1 n2 n12 ht1 ht2 hx1 hx2
    (B17_card_centralizer_le _ _ ht hx) w0 w1 w2 t' h'

end CFSG.LeanEval.Ore.BD
