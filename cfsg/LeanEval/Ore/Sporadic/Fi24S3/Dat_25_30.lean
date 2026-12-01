module

public import LeanEval.Ore.Sporadic.Fi24S3.Chunks
import CFSG.Certificates.Kernel.Common.Harness

public section

namespace CFSG.LeanEval.Ore.Fi24S3

open CFSG.Sporadic.Fi24 CFSG.LeanEval.Ore.Fi24K CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt

set_option Elab.async false
set_option maxRecDepth 100000

/-- the Fi23 word of ATLAS class `30` -/
@[expose] def W_25_30 : List ℕ := [
    0, 1, 1, 1, 0, 1, 0, 0, 1, 1, 1, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1,
    0, 1, 0, 1, 1, 0, 1, 1, 0, 0, 1, 1, 0, 1, 0, 1, 0, 1, 1, 0, 1, 0, 1, 1
  ]

/-- the Fi24' representative word (class index `25`) -/
@[expose] def G_25_30 : List ℕ := [
    18, 8, 11, 5, 13
  ]

/-- the conjugator `x · z` (chain letters) -/
@[expose] def XZ_25_30 : List ℕ := [
    15, 0, 16, 9, 3, 7, 25, 22, 14, 7, 9, 14, 8, 14, 12, 8, 13, 14, 12, 14, 12, 14, 23, 24,
    17, 24
  ]

@[expose] def LWL_25_30 : List ℕ := (liftWord W_25_30).map zl

@[expose] def csL_25_30 : List (List ℕ) := chunks 1000 XZ_25_30 ++ chunks 1000 LWL_25_30
@[expose] def csR_25_30 : List (List ℕ) := [G_25_30] ++ chunks 1000 XZ_25_30

@[expose] def qL0_25_30 : List ℕ := [
    160381, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0
  ]
@[expose] def qR0_25_30 : List ℕ := [
    160381, 160381, 0
  ]

@[expose] def qL1_25_30 : List ℕ := [
    31677, 228164, 235128, 301319, 95758, 80513, 288913, 35007, 44990, 1601, 251100, 40133, 288053, 261270, 146450, 205320, 139975, 112915, 305530
  ]
@[expose] def qR1_25_30 : List ℕ := [
    31677, 50494, 305530
  ]

@[expose] def qL2_25_30 : List ℕ := [
    303868, 100242, 249647, 142099, 228057, 237333, 218677, 212061, 167749, 17851, 173349, 65380, 263341, 170222, 229083, 62317, 302833, 7400, 5604
  ]
@[expose] def qR2_25_30 : List ℕ := [
    303868, 9217, 5604
  ]

@[expose] def qL3_25_30 : List ℕ := [
    46411, 3476, 207906, 247679, 225950, 55537, 116877, 178288, 218135, 25936, 182604, 123309, 145410, 219987, 300668, 262102, 39178, 287102, 221549
  ]
@[expose] def qR3_25_30 : List ℕ := [
    46411, 4341, 221549
  ]

@[expose] def qL4_25_30 : List ℕ := [
    237793, 87880, 127498, 224337, 72925, 172575, 246730, 50989, 302811, 105024, 76397, 132093, 115755, 140532, 158523, 79335, 141794, 171181, 266275
  ]
@[expose] def qR4_25_30 : List ℕ := [
    237793, 265390, 266275
  ]

@[expose] def qL5_25_30 : List ℕ := [
    236510, 277725, 300013, 197071, 292276, 89198, 293423, 281857, 227873, 34886, 112601, 289466, 183913, 142902, 2828, 235839, 74676, 36431, 186844
  ]
@[expose] def qR5_25_30 : List ℕ := [
    236510, 131963, 186844
  ]

end CFSG.LeanEval.Ore.Fi24S3
