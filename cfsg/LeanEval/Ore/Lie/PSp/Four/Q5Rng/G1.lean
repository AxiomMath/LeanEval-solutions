module

public import LeanEval.Ore.Lie.PSp.Four.Q5Rng.R30
public import LeanEval.Ore.Lie.PSp.Four.Q5Rng.R31
public import LeanEval.Ore.Lie.PSp.Four.Q5Rng.R32
public import LeanEval.Ore.Lie.PSp.Four.Q5Rng.R33
public import LeanEval.Ore.Lie.PSp.Four.Q5Rng.R34
public import LeanEval.Ore.Lie.PSp.Four.Q5Rng.R35
public import LeanEval.Ore.Lie.PSp.Four.Q5Rng.R36
public import LeanEval.Ore.Lie.PSp.Four.Q5Rng.R37
public import LeanEval.Ore.Lie.PSp.Four.Q5Rng.R38
public import LeanEval.Ore.Lie.PSp.Four.Q5Rng.R39
public import LeanEval.Ore.Lie.PSp.Four.Q5Rng.R40
public import LeanEval.Ore.Lie.PSp.Four.Q5Rng.R41
public import LeanEval.Ore.Lie.PSp.Four.Q5Rng.R42
public import LeanEval.Ore.Lie.PSp.Four.Q5Rng.R43
public import LeanEval.Ore.Lie.PSp.Four.Q5Rng.R44
public import LeanEval.Ore.Lie.PSp.Four.Q5Rng.R45
public import LeanEval.Ore.Lie.PSp.Four.Q5Rng.R46
public import LeanEval.Ore.Lie.PSp.Four.Q5Rng.R47
public import LeanEval.Ore.Lie.PSp.Four.Q5Rng.R48
public import LeanEval.Ore.Lie.PSp.Four.Q5Rng.R49
public import LeanEval.Ore.Lie.PSp.Four.Q5Rng.R50
public import LeanEval.Ore.Lie.PSp.Four.Q5Rng.R51
public import LeanEval.Ore.Lie.PSp.Four.Q5Rng.R52
public import LeanEval.Ore.Lie.PSp.Four.Q5Rng.R53
public import LeanEval.Ore.Lie.PSp.Four.Q5Rng.R54
public import LeanEval.Ore.Lie.PSp.Four.Q5Rng.R55
public import LeanEval.Ore.Lie.PSp.Four.Q5Rng.R56
public import LeanEval.Ore.Lie.PSp.Four.Q5Rng.R57
public import LeanEval.Ore.Lie.PSp.Four.Q5Rng.R58
public import LeanEval.Ore.Lie.PSp.Four.Q5Rng.R59

set_option maxRecDepth 100000

public section

namespace CFSG.LeanEval.Ore.PSp4.Q5Tab

open CFSG.LeanEval.Ore.Sporadic

theorem rgrp1 : ∀ i, 3000 ≤ i → i < 6000 →
    tabC D p d w letM par lab idc v0c S T W i = true :=
  rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (tabRange_spec 3000 100 rng30) (tabRange_spec 3100 100 rng31)) (tabRange_spec 3200 100 rng32)) (tabRange_spec 3300 100 rng33)) (tabRange_spec 3400 100 rng34)) (tabRange_spec 3500 100 rng35)) (tabRange_spec 3600 100 rng36)) (tabRange_spec 3700 100 rng37)) (tabRange_spec 3800 100 rng38)) (tabRange_spec 3900 100 rng39)) (tabRange_spec 4000 100 rng40)) (tabRange_spec 4100 100 rng41)) (tabRange_spec 4200 100 rng42)) (tabRange_spec 4300 100 rng43)) (tabRange_spec 4400 100 rng44)) (tabRange_spec 4500 100 rng45)) (tabRange_spec 4600 100 rng46)) (tabRange_spec 4700 100 rng47)) (tabRange_spec 4800 100 rng48)) (tabRange_spec 4900 100 rng49)) (tabRange_spec 5000 100 rng50)) (tabRange_spec 5100 100 rng51)) (tabRange_spec 5200 100 rng52)) (tabRange_spec 5300 100 rng53)) (tabRange_spec 5400 100 rng54)) (tabRange_spec 5500 100 rng55)) (tabRange_spec 5600 100 rng56)) (tabRange_spec 5700 100 rng57)) (tabRange_spec 5800 100 rng58)) (tabRange_spec 5900 100 rng59)

end CFSG.LeanEval.Ore.PSp4.Q5Tab
