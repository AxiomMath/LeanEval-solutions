module

public import LeanEval.Ore.Lie.PSp.Four.Q5Rng.R60
public import LeanEval.Ore.Lie.PSp.Four.Q5Rng.R61
public import LeanEval.Ore.Lie.PSp.Four.Q5Rng.R62
public import LeanEval.Ore.Lie.PSp.Four.Q5Rng.R63
public import LeanEval.Ore.Lie.PSp.Four.Q5Rng.R64
public import LeanEval.Ore.Lie.PSp.Four.Q5Rng.R65
public import LeanEval.Ore.Lie.PSp.Four.Q5Rng.R66
public import LeanEval.Ore.Lie.PSp.Four.Q5Rng.R67
public import LeanEval.Ore.Lie.PSp.Four.Q5Rng.R68
public import LeanEval.Ore.Lie.PSp.Four.Q5Rng.R69
public import LeanEval.Ore.Lie.PSp.Four.Q5Rng.R70
public import LeanEval.Ore.Lie.PSp.Four.Q5Rng.R71
public import LeanEval.Ore.Lie.PSp.Four.Q5Rng.R72
public import LeanEval.Ore.Lie.PSp.Four.Q5Rng.R73
public import LeanEval.Ore.Lie.PSp.Four.Q5Rng.R74
public import LeanEval.Ore.Lie.PSp.Four.Q5Rng.R75
public import LeanEval.Ore.Lie.PSp.Four.Q5Rng.R76
public import LeanEval.Ore.Lie.PSp.Four.Q5Rng.R77
public import LeanEval.Ore.Lie.PSp.Four.Q5Rng.R78
public import LeanEval.Ore.Lie.PSp.Four.Q5Rng.R79
public import LeanEval.Ore.Lie.PSp.Four.Q5Rng.R80

set_option maxRecDepth 100000

public section

namespace CFSG.LeanEval.Ore.PSp4.Q5Tab

open CFSG.LeanEval.Ore.Sporadic

theorem rgrp2 : ∀ i, 6000 ≤ i → i < 8100 →
    tabC D p d w letM par lab idc v0c S T W i = true :=
  rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (tabRange_spec 6000 100 rng60) (tabRange_spec 6100 100 rng61)) (tabRange_spec 6200 100 rng62)) (tabRange_spec 6300 100 rng63)) (tabRange_spec 6400 100 rng64)) (tabRange_spec 6500 100 rng65)) (tabRange_spec 6600 100 rng66)) (tabRange_spec 6700 100 rng67)) (tabRange_spec 6800 100 rng68)) (tabRange_spec 6900 100 rng69)) (tabRange_spec 7000 100 rng70)) (tabRange_spec 7100 100 rng71)) (tabRange_spec 7200 100 rng72)) (tabRange_spec 7300 100 rng73)) (tabRange_spec 7400 100 rng74)) (tabRange_spec 7500 100 rng75)) (tabRange_spec 7600 100 rng76)) (tabRange_spec 7700 100 rng77)) (tabRange_spec 7800 100 rng78)) (tabRange_spec 7900 100 rng79)) (tabRange_spec 8000 100 rng80)

end CFSG.LeanEval.Ore.PSp4.Q5Tab
