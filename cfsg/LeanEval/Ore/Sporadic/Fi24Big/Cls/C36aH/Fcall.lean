module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36aH.Fcgrp_0

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000

theorem C36aH_fchk : (C36aH_F).all (fixChk C36aH_cs 18) = true := by
  refine all_of_slices _ 13 40 _ (by decide +kernel) ?_
  intro j hj
  have : (0 ≤ j ∧ j < 13) := by omega
  rcases this with h
  · exact C36aH_fchk_g0 j (by omega) (by omega)

end CFSG.LeanEval.Ore.Fi24S
