module

public import LeanEval.Ore.Sporadic.Fi24S3.Chunks
import CFSG.Certificates.Kernel.Common.Harness

public section

namespace CFSG.LeanEval.Ore.Fi24S3

open CFSG.Sporadic.Fi24 CFSG.LeanEval.Ore.Fi24K CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt

set_option Elab.async false
set_option maxRecDepth 100000

/-- the Fi23 word of ATLAS class `84` -/
@[expose] def W_82_84 : List ℕ := [
    1, 1, 0, 1, 0, 1, 0, 1, 1, 0, 1, 0, 1, 0, 1, 0
  ]

/-- the Fi24' representative word (class index `82`) -/
@[expose] def G_82_84 : List ℕ := [
    9, 5, 5, 23, 4
  ]

/-- the conjugator `x · z` (chain letters) -/
@[expose] def XZ_82_84 : List ℕ := [
    6, 18, 8, 5, 0, 9, 22, 20, 10, 5, 11, 17, 11, 20, 9, 14, 14, 16, 25, 13, 15, 15, 16, 19,
    25
  ]

@[expose] def LWL_82_84 : List ℕ := (liftWord W_82_84).map zl

@[expose] def csL_82_84 : List (List ℕ) := chunks 1000 XZ_82_84 ++ chunks 1000 LWL_82_84
@[expose] def csR_82_84 : List (List ℕ) := [G_82_84] ++ chunks 1000 XZ_82_84

@[expose] def qL0_82_84 : List ℕ := [
    136429, 0, 0, 0, 0, 0, 0, 0
  ]
@[expose] def qR0_82_84 : List ℕ := [
    136429, 136429, 0
  ]

@[expose] def qL1_82_84 : List ℕ := [
    138105, 58312, 245009, 10753, 201244, 150250, 255776, 305530
  ]
@[expose] def qR1_82_84 : List ℕ := [
    138105, 176796, 305530
  ]

@[expose] def qL2_82_84 : List ℕ := [
    240205, 265897, 255506, 166595, 209996, 149986, 245950, 5604
  ]
@[expose] def qR2_82_84 : List ℕ := [
    240205, 209156, 5604
  ]

@[expose] def qL3_82_84 : List ℕ := [
    61983, 285460, 163080, 88152, 23253, 101055, 287077, 221549
  ]
@[expose] def qR3_82_84 : List ℕ := [
    61983, 111536, 221549
  ]

@[expose] def qL4_82_84 : List ℕ := [
    6168, 201461, 297795, 292588, 285967, 79525, 68660, 266275
  ]
@[expose] def qR4_82_84 : List ℕ := [
    6168, 185976, 266275
  ]

@[expose] def qL5_82_84 : List ℕ := [
    43413, 140415, 107823, 305096, 240480, 270277, 251968, 186844
  ]
@[expose] def qR5_82_84 : List ℕ := [
    43413, 286589, 186844
  ]

end CFSG.LeanEval.Ore.Fi24S3
