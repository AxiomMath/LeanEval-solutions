module

public import LeanEval.Ore.Sporadic.Fi24S3.Chunks
import CFSG.Certificates.Kernel.Common.Harness

public section

namespace CFSG.LeanEval.Ore.Fi24S3

open CFSG.Sporadic.Fi24 CFSG.LeanEval.Ore.Fi24K CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt

set_option Elab.async false
set_option maxRecDepth 100000

/-- the Fi23 word of ATLAS class `57` -/
@[expose] def W_50_57 : List ℕ := [
    0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 1, 0, 1, 1, 0, 1,
    0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 1, 0, 1, 1
  ]

/-- the Fi24' representative word (class index `50`) -/
@[expose] def G_50_57 : List ℕ := [
    22, 8, 25, 10, 19
  ]

/-- the conjugator `x · z` (chain letters) -/
@[expose] def XZ_50_57 : List ℕ := [
    8, 19, 13, 0, 4, 7, 4, 8, 14, 5, 12, 11, 11, 20, 11, 13, 16, 14, 20, 14, 13, 16, 21, 16,
    23, 24
  ]

@[expose] def LWL_50_57 : List ℕ := (liftWord W_50_57).map zl

@[expose] def csL_50_57 : List (List ℕ) := chunks 1000 XZ_50_57 ++ chunks 1000 LWL_50_57
@[expose] def csR_50_57 : List (List ℕ) := [G_50_57] ++ chunks 1000 XZ_50_57

@[expose] def qL0_50_57 : List ℕ := [
    247806, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0
  ]
@[expose] def qR0_50_57 : List ℕ := [
    247806, 247806, 0
  ]

@[expose] def qL1_50_57 : List ℕ := [
    24002, 221718, 261225, 44416, 211253, 168925, 254688, 101749, 189094, 152788, 57042, 267029, 50053, 278317, 68559, 92031, 305530
  ]
@[expose] def qR1_50_57 : List ℕ := [
    24002, 297490, 305530
  ]

@[expose] def qL2_50_57 : List ℕ := [
    181161, 151854, 118689, 248516, 171720, 191437, 272305, 74861, 105360, 134394, 192530, 107315, 63924, 16699, 134789, 185915, 5604
  ]
@[expose] def qR2_50_57 : List ℕ := [
    181161, 3823, 5604
  ]

@[expose] def qL3_50_57 : List ℕ := [
    298339, 257735, 260716, 218204, 290707, 48298, 62512, 8386, 218204, 157566, 293998, 119237, 184574, 67899, 297915, 2888, 221549
  ]
@[expose] def qR3_50_57 : List ℕ := [
    298339, 157847, 221549
  ]

@[expose] def qL4_50_57 : List ℕ := [
    207143, 258977, 60708, 297515, 167745, 69717, 136, 8347, 64277, 30745, 293284, 250670, 135592, 191471, 219988, 156747, 266275
  ]
@[expose] def qR4_50_57 : List ℕ := [
    207143, 219132, 266275
  ]

@[expose] def qL5_50_57 : List ℕ := [
    232932, 271383, 19448, 247548, 172704, 119821, 217171, 81768, 68129, 303701, 2026, 93475, 133219, 128276, 143399, 248315, 186844
  ]
@[expose] def qR5_50_57 : List ℕ := [
    232932, 162565, 186844
  ]

end CFSG.LeanEval.Ore.Fi24S3
