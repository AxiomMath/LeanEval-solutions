module

public import LeanEval.Ore.Sporadic.Fi24S3.Chunks
import CFSG.Certificates.Kernel.Common.Harness

public section

namespace CFSG.LeanEval.Ore.Fi24S3

open CFSG.Sporadic.Fi24 CFSG.LeanEval.Ore.Fi24K CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt

set_option Elab.async false
set_option maxRecDepth 100000

/-- the Fi23 word of ATLAS class `95` -/
@[expose] def W_99_95 : List ℕ := [
    1, 1, 1, 1, 0, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1, 1, 0, 1, 0, 0, 0, 1, 0, 1,
    1, 0, 1, 0
  ]

/-- the Fi24' representative word (class index `99`) -/
@[expose] def G_99_95 : List ℕ := [
    15, 11, 22, 10, 20
  ]

/-- the conjugator `x · z` (chain letters) -/
@[expose] def XZ_99_95 : List ℕ := [
    17, 8, 21, 13, 5, 11, 13, 10, 12, 9, 12, 14, 12, 14, 14, 17, 14, 16, 24, 23, 25
  ]

@[expose] def LWL_99_95 : List ℕ := (liftWord W_99_95).map zl

@[expose] def csL_99_95 : List (List ℕ) := chunks 1000 XZ_99_95 ++ chunks 1000 LWL_99_95
@[expose] def csR_99_95 : List (List ℕ) := [G_99_95] ++ chunks 1000 XZ_99_95

@[expose] def qL0_99_95 : List ℕ := [
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0
  ]
@[expose] def qR0_99_95 : List ℕ := [
    0, 0, 0
  ]

@[expose] def qL1_99_95 : List ℕ := [
    8355, 189590, 160601, 32634, 179690, 13911, 292011, 115280, 85414, 111824, 171421, 305530
  ]
@[expose] def qR1_99_95 : List ℕ := [
    8355, 26887, 305530
  ]

@[expose] def qL2_99_95 : List ℕ := [
    84178, 182189, 268708, 136961, 163012, 79556, 119952, 94778, 243973, 221725, 161796, 5604
  ]
@[expose] def qR2_99_95 : List ℕ := [
    84178, 18372, 5604
  ]

@[expose] def qL3_99_95 : List ℕ := [
    164943, 29456, 125925, 45785, 227504, 167219, 183682, 158800, 280278, 1009, 32663, 221549
  ]
@[expose] def qR3_99_95 : List ℕ := [
    164943, 163572, 221549
  ]

@[expose] def qL4_99_95 : List ℕ := [
    63226, 553, 139953, 167768, 92334, 302360, 117434, 7375, 287168, 173564, 91725, 266275
  ]
@[expose] def qR4_99_95 : List ℕ := [
    63226, 97373, 266275
  ]

@[expose] def qL5_99_95 : List ℕ := [
    204542, 91424, 241141, 119218, 133486, 210395, 179731, 82693, 178717, 118726, 89631, 186844
  ]
@[expose] def qR5_99_95 : List ℕ := [
    204542, 218595, 186844
  ]

end CFSG.LeanEval.Ore.Fi24S3
