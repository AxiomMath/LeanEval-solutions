module

public import LeanEval.Ore.Lie.PSp.Four.Q5Rng.R0
public import LeanEval.Ore.Lie.PSp.Four.Q5Rng.R1
public import LeanEval.Ore.Lie.PSp.Four.Q5Rng.R2
public import LeanEval.Ore.Lie.PSp.Four.Q5Rng.R3
public import LeanEval.Ore.Lie.PSp.Four.Q5Rng.R4
public import LeanEval.Ore.Lie.PSp.Four.Q5Rng.R5
public import LeanEval.Ore.Lie.PSp.Four.Q5Rng.R6
public import LeanEval.Ore.Lie.PSp.Four.Q5Rng.R7
public import LeanEval.Ore.Lie.PSp.Four.Q5Rng.R8
public import LeanEval.Ore.Lie.PSp.Four.Q5Rng.R9
public import LeanEval.Ore.Lie.PSp.Four.Q5Rng.R10
public import LeanEval.Ore.Lie.PSp.Four.Q5Rng.R11
public import LeanEval.Ore.Lie.PSp.Four.Q5Rng.R12
public import LeanEval.Ore.Lie.PSp.Four.Q5Rng.R13
public import LeanEval.Ore.Lie.PSp.Four.Q5Rng.R14
public import LeanEval.Ore.Lie.PSp.Four.Q5Rng.R15
public import LeanEval.Ore.Lie.PSp.Four.Q5Rng.R16
public import LeanEval.Ore.Lie.PSp.Four.Q5Rng.R17
public import LeanEval.Ore.Lie.PSp.Four.Q5Rng.R18
public import LeanEval.Ore.Lie.PSp.Four.Q5Rng.R19
public import LeanEval.Ore.Lie.PSp.Four.Q5Rng.R20
public import LeanEval.Ore.Lie.PSp.Four.Q5Rng.R21
public import LeanEval.Ore.Lie.PSp.Four.Q5Rng.R22
public import LeanEval.Ore.Lie.PSp.Four.Q5Rng.R23
public import LeanEval.Ore.Lie.PSp.Four.Q5Rng.R24
public import LeanEval.Ore.Lie.PSp.Four.Q5Rng.R25
public import LeanEval.Ore.Lie.PSp.Four.Q5Rng.R26
public import LeanEval.Ore.Lie.PSp.Four.Q5Rng.R27
public import LeanEval.Ore.Lie.PSp.Four.Q5Rng.R28
public import LeanEval.Ore.Lie.PSp.Four.Q5Rng.R29

set_option maxRecDepth 100000

public section

namespace CFSG.LeanEval.Ore.PSp4.Q5Tab

open CFSG.LeanEval.Ore.Sporadic

theorem rgrp0 : ∀ i, 0 ≤ i → i < 3000 →
    tabC D p d w letM par lab idc v0c S T W i = true :=
  rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (tabRange_spec 0 100 rng0) (tabRange_spec 100 100 rng1)) (tabRange_spec 200 100 rng2)) (tabRange_spec 300 100 rng3)) (tabRange_spec 400 100 rng4)) (tabRange_spec 500 100 rng5)) (tabRange_spec 600 100 rng6)) (tabRange_spec 700 100 rng7)) (tabRange_spec 800 100 rng8)) (tabRange_spec 900 100 rng9)) (tabRange_spec 1000 100 rng10)) (tabRange_spec 1100 100 rng11)) (tabRange_spec 1200 100 rng12)) (tabRange_spec 1300 100 rng13)) (tabRange_spec 1400 100 rng14)) (tabRange_spec 1500 100 rng15)) (tabRange_spec 1600 100 rng16)) (tabRange_spec 1700 100 rng17)) (tabRange_spec 1800 100 rng18)) (tabRange_spec 1900 100 rng19)) (tabRange_spec 2000 100 rng20)) (tabRange_spec 2100 100 rng21)) (tabRange_spec 2200 100 rng22)) (tabRange_spec 2300 100 rng23)) (tabRange_spec 2400 100 rng24)) (tabRange_spec 2500 100 rng25)) (tabRange_spec 2600 100 rng26)) (tabRange_spec 2700 100 rng27)) (tabRange_spec 2800 100 rng28)) (tabRange_spec 2900 100 rng29)

end CFSG.LeanEval.Ore.PSp4.Q5Tab
