module

public import LeanEval.Ore.Sporadic.Fi24S3.Chunks
import CFSG.Certificates.Kernel.Common.Harness

public section

namespace CFSG.LeanEval.Ore.Fi24S3

open CFSG.Sporadic.Fi24 CFSG.LeanEval.Ore.Fi24K CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt

set_option Elab.async false
set_option maxRecDepth 100000

/-- the Fi23 word of ATLAS class `56` -/
@[expose] def W_50_56 : List ℕ := [
    0, 1, 0, 1, 0, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0
  ]

/-- the Fi24' representative word (class index `50`) -/
@[expose] def G_50_56 : List ℕ := [
    22, 8, 25, 10, 19
  ]

/-- the conjugator `x · z` (chain letters) -/
@[expose] def XZ_50_56 : List ℕ := [
    0, 25, 16, 14, 0, 9, 23, 9, 25, 5, 13, 20, 16, 15, 11, 19, 14, 12, 22, 21, 14, 17, 21, 25
  ]

@[expose] def LWL_50_56 : List ℕ := (liftWord W_50_56).map zl

@[expose] def csL_50_56 : List (List ℕ) := chunks 1000 XZ_50_56 ++ chunks 1000 LWL_50_56
@[expose] def csR_50_56 : List (List ℕ) := [G_50_56] ++ chunks 1000 XZ_50_56

@[expose] def qL0_50_56 : List ℕ := [
    73618, 0, 0, 0, 0, 0, 0, 0, 0
  ]
@[expose] def qR0_50_56 : List ℕ := [
    73618, 73618, 0
  ]

@[expose] def qL1_50_56 : List ℕ := [
    53361, 178932, 123944, 111502, 114477, 274068, 27890, 103423, 305530
  ]
@[expose] def qR1_50_56 : List ℕ := [
    53361, 25208, 305530
  ]

@[expose] def qL2_50_56 : List ℕ := [
    201188, 184618, 117930, 283162, 231265, 18258, 144192, 237829, 5604
  ]
@[expose] def qR2_50_56 : List ℕ := [
    201188, 245664, 5604
  ]

@[expose] def qL3_50_56 : List ℕ := [
    183233, 299319, 85956, 26013, 188562, 262476, 16701, 252160, 221549
  ]
@[expose] def qR3_50_56 : List ℕ := [
    183233, 244277, 221549
  ]

@[expose] def qL4_50_56 : List ℕ := [
    293116, 250068, 529, 187811, 49769, 102869, 222849, 267043, 266275
  ]
@[expose] def qR4_50_56 : List ℕ := [
    293116, 304269, 266275
  ]

@[expose] def qL5_50_56 : List ℕ := [
    130085, 261789, 63489, 135257, 120108, 154858, 34334, 147478, 186844
  ]
@[expose] def qR5_50_56 : List ℕ := [
    130085, 118970, 186844
  ]

end CFSG.LeanEval.Ore.Fi24S3
