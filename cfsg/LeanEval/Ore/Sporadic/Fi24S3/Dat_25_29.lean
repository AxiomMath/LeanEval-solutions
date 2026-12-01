module

public import LeanEval.Ore.Sporadic.Fi24S3.Chunks
import CFSG.Certificates.Kernel.Common.Harness

public section

namespace CFSG.LeanEval.Ore.Fi24S3

open CFSG.Sporadic.Fi24 CFSG.LeanEval.Ore.Fi24K CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt

set_option Elab.async false
set_option maxRecDepth 100000

/-- the Fi23 word of ATLAS class `29` -/
@[expose] def W_25_29 : List ℕ := [
    1, 0, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 1, 0, 1, 1, 0, 1, 0, 1, 0, 1,
    0, 1, 0, 1, 1, 0, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1
  ]

/-- the Fi24' representative word (class index `25`) -/
@[expose] def G_25_29 : List ℕ := [
    18, 8, 11, 5, 13
  ]

/-- the conjugator `x · z` (chain letters) -/
@[expose] def XZ_25_29 : List ℕ := [
    6, 20, 10, 12, 3, 4, 10, 14, 20, 14, 6, 9, 17, 24, 10, 8, 25, 13, 15, 25, 22, 14, 22, 20,
    18
  ]

@[expose] def LWL_25_29 : List ℕ := (liftWord W_25_29).map zl

@[expose] def csL_25_29 : List (List ℕ) := chunks 1000 XZ_25_29 ++ chunks 1000 LWL_25_29
@[expose] def csR_25_29 : List (List ℕ) := [G_25_29] ++ chunks 1000 XZ_25_29

@[expose] def qL0_25_29 : List ℕ := [
    140380, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0
  ]
@[expose] def qR0_25_29 : List ℕ := [
    140380, 140380, 0
  ]

@[expose] def qL1_25_29 : List ℕ := [
    112398, 248073, 195024, 157626, 44827, 76702, 45902, 30492, 297003, 12323, 72489, 184444, 183688, 60262, 105526, 305530
  ]
@[expose] def qR1_25_29 : List ℕ := [
    112398, 33062, 305530
  ]

@[expose] def qL2_25_29 : List ℕ := [
    281386, 258838, 86065, 202793, 81783, 4635, 67767, 223000, 67732, 189874, 97483, 128765, 82110, 106108, 153489, 5604
  ]
@[expose] def qR2_25_29 : List ℕ := [
    281386, 19608, 5604
  ]

@[expose] def qL3_25_29 : List ℕ := [
    883, 207972, 227930, 46525, 180178, 256947, 274316, 129765, 198292, 123770, 300489, 231300, 150221, 247886, 151941, 221549
  ]
@[expose] def qR3_25_29 : List ℕ := [
    883, 152979, 221549
  ]

@[expose] def qL4_25_29 : List ℕ := [
    267317, 31615, 219575, 236498, 186389, 175129, 70303, 82328, 92813, 151373, 293306, 266768, 269529, 176723, 278349, 266275
  ]
@[expose] def qR4_25_29 : List ℕ := [
    267317, 129015, 266275
  ]

@[expose] def qL5_25_29 : List ℕ := [
    267587, 43634, 119438, 149516, 289498, 231790, 110616, 232400, 172958, 15543, 63401, 212560, 292450, 269719, 229578, 186844
  ]
@[expose] def qR5_25_29 : List ℕ := [
    267587, 78758, 186844
  ]

end CFSG.LeanEval.Ore.Fi24S3
