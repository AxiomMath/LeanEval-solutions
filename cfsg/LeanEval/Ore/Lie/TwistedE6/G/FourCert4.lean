module

public import LeanEval.Ore.Lie.TwistedE6.G.FourCert3

/-!
# ²E₆(4), node 0: kernel checks tying the literal matrices to `N6'`
-/

public section

namespace CFSG.LeanEval.Ore.TwistedE6Core

open CFSG.LieType.Steinberg.Minuscule CFSG.LeanEval.Ore.ExcResidue

theorem G0_mul : matL 6 6 G0rows * matL 6 6 G0irows = 1 := by
  unfold matL G0rows G0irows; decide +kernel

theorem G0i_mul : matL 6 6 G0irows * matL 6 6 G0rows = 1 := by
  unfold matL G0rows G0irows; decide +kernel

set_option maxRecDepth 100000 in
theorem F0_eq : matL e6Data.d e6Data.d F0rows = N6' (matL 6 6 G0rows) (matL 6 6 G0irows) := by
  unfold N6' blockM' matL F0rows G0rows G0irows; decide +kernel

set_option maxRecDepth 100000 in
theorem F0i_eq : matL e6Data.d e6Data.d F0irows = N6' (matL 6 6 G0irows) (matL 6 6 G0rows) := by
  unfold N6' blockM' matL F0irows G0rows G0irows; decide +kernel

end CFSG.LeanEval.Ore.TwistedE6Core
