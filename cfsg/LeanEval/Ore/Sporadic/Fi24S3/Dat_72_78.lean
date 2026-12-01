module

public import LeanEval.Ore.Sporadic.Fi24S3.Chunks
import CFSG.Certificates.Kernel.Common.Harness

public section

namespace CFSG.LeanEval.Ore.Fi24S3

open CFSG.Sporadic.Fi24 CFSG.LeanEval.Ore.Fi24K CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt

set_option Elab.async false
set_option maxRecDepth 100000

/-- the Fi23 word of ATLAS class `78` -/
@[expose] def W_72_78 : List ℕ := [
    0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 1, 0, 1, 1, 0,
    1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 1, 1, 1
  ]

/-- the Fi24' representative word (class index `72`) -/
@[expose] def G_72_78 : List ℕ := [
    21, 4, 10, 10, 14
  ]

/-- the conjugator `x · z` (chain letters) -/
@[expose] def XZ_72_78 : List ℕ := [
    21, 9, 16, 0, 14, 10, 6, 24, 5, 17, 13, 15, 19, 11, 13, 14, 20, 14, 23, 14, 13, 16, 23, 18,
    24
  ]

@[expose] def LWL_72_78 : List ℕ := (liftWord W_72_78).map zl

@[expose] def csL_72_78 : List (List ℕ) := chunks 1000 XZ_72_78 ++ chunks 1000 LWL_72_78
@[expose] def csR_72_78 : List (List ℕ) := [G_72_78] ++ chunks 1000 XZ_72_78

@[expose] def qL0_72_78 : List ℕ := [
    183509, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0
  ]
@[expose] def qR0_72_78 : List ℕ := [
    183509, 183509, 0
  ]

@[expose] def qL1_72_78 : List ℕ := [
    221729, 281603, 169315, 100198, 48970, 22089, 84955, 277516, 107051, 3176, 76559, 201835, 142373, 278608, 67076, 33145, 305530
  ]
@[expose] def qR1_72_78 : List ℕ := [
    221729, 12748, 305530
  ]

@[expose] def qL2_72_78 : List ℕ := [
    180794, 18944, 190438, 252053, 125715, 75466, 43558, 62546, 177477, 247068, 64773, 277067, 40022, 293355, 189459, 298258, 5604
  ]
@[expose] def qR2_72_78 : List ℕ := [
    180794, 84899, 5604
  ]

@[expose] def qL3_72_78 : List ℕ := [
    177166, 197607, 71566, 60492, 58368, 92835, 129156, 96153, 138423, 8499, 137251, 216833, 24898, 187621, 107337, 259942, 221549
  ]
@[expose] def qR3_72_78 : List ℕ := [
    177166, 176911, 221549
  ]

@[expose] def qL4_72_78 : List ℕ := [
    155814, 174903, 82801, 106565, 157459, 259284, 16609, 192695, 200787, 257693, 109801, 178039, 299130, 10713, 99620, 266659, 266275
  ]
@[expose] def qR4_72_78 : List ℕ := [
    155814, 301742, 266275
  ]

@[expose] def qL5_72_78 : List ℕ := [
    289357, 234964, 73750, 196560, 55812, 198443, 213459, 153306, 207379, 33918, 40385, 262762, 104933, 84128, 205271, 167821, 186844
  ]
@[expose] def qR5_72_78 : List ℕ := [
    289357, 199541, 186844
  ]

end CFSG.LeanEval.Ore.Fi24S3
