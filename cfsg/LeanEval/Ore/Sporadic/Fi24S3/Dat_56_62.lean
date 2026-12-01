module

public import LeanEval.Ore.Sporadic.Fi24S3.Chunks
import CFSG.Certificates.Kernel.Common.Harness

public section

namespace CFSG.LeanEval.Ore.Fi24S3

open CFSG.Sporadic.Fi24 CFSG.LeanEval.Ore.Fi24K CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt

set_option Elab.async false
set_option maxRecDepth 100000

/-- the Fi23 word of ATLAS class `62` -/
@[expose] def W_56_62 : List ℕ := [
    0, 0, 1, 0, 1, 1, 0, 1, 0, 1, 0, 0, 0, 1, 1, 0, 1, 0, 1, 0, 1, 1, 1, 1,
    0, 1, 1, 0, 1, 1, 0, 1
  ]

/-- the Fi24' representative word (class index `56`) -/
@[expose] def G_56_62 : List ℕ := [
    9, 14, 4, 18, 21
  ]

/-- the conjugator `x · z` (chain letters) -/
@[expose] def XZ_56_62 : List ℕ := [
    21, 6, 21, 11, 4, 10, 18, 23, 11, 9, 13, 22, 13, 14, 12, 14, 17, 22, 18
  ]

@[expose] def LWL_56_62 : List ℕ := (liftWord W_56_62).map zl

@[expose] def csL_56_62 : List (List ℕ) := chunks 1000 XZ_56_62 ++ chunks 1000 LWL_56_62
@[expose] def csR_56_62 : List (List ℕ) := [G_56_62] ++ chunks 1000 XZ_56_62

@[expose] def qL0_56_62 : List ℕ := [
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0
  ]
@[expose] def qR0_56_62 : List ℕ := [
    0, 0, 0
  ]

@[expose] def qL1_56_62 : List ℕ := [
    262090, 102314, 91862, 126517, 206768, 174661, 58304, 79673, 101275, 289757, 98610, 248776, 305530
  ]
@[expose] def qR1_56_62 : List ℕ := [
    262090, 198260, 305530
  ]

@[expose] def qL2_56_62 : List ℕ := [
    293049, 263363, 280281, 302233, 29252, 48518, 176219, 110542, 101934, 76330, 181854, 3748, 5604
  ]
@[expose] def qR2_56_62 : List ℕ := [
    293049, 305413, 5604
  ]

@[expose] def qL3_56_62 : List ℕ := [
    54696, 236941, 271703, 75628, 194245, 71090, 299806, 113385, 167217, 34944, 273211, 267713, 221549
  ]
@[expose] def qR3_56_62 : List ℕ := [
    54696, 201395, 221549
  ]

@[expose] def qL4_56_62 : List ℕ := [
    303032, 140177, 58854, 8567, 284647, 227624, 55177, 13976, 138884, 166413, 298389, 141223, 266275
  ]
@[expose] def qR4_56_62 : List ℕ := [
    303032, 265749, 266275
  ]

@[expose] def qL5_56_62 : List ℕ := [
    265264, 305006, 277871, 10294, 159125, 292144, 43945, 197178, 241150, 262617, 88382, 229735, 186844
  ]
@[expose] def qR5_56_62 : List ℕ := [
    265264, 188058, 186844
  ]

end CFSG.LeanEval.Ore.Fi24S3
