module

public import LeanEval.Ore.Sporadic.Fi24S3.Chunks
import CFSG.Certificates.Kernel.Common.Harness

public section

namespace CFSG.LeanEval.Ore.Fi24S3

open CFSG.Sporadic.Fi24 CFSG.LeanEval.Ore.Fi24K CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt

set_option Elab.async false
set_option maxRecDepth 100000

/-- the Fi23 word of ATLAS class `63` -/
@[expose] def W_56_63 : List ℕ := [
    0, 1, 0, 1, 1, 1, 1, 0, 1, 1, 1, 1, 0, 1, 1, 0, 1, 0, 1, 0, 0, 1, 1, 0,
    0, 0, 1, 0, 0, 0, 1, 1, 0, 1, 0, 1, 1, 0, 1, 1, 0, 1
  ]

/-- the Fi24' representative word (class index `56`) -/
@[expose] def G_56_63 : List ℕ := [
    9, 14, 4, 18, 21
  ]

/-- the conjugator `x · z` (chain letters) -/
@[expose] def XZ_56_63 : List ℕ := [
    8, 0, 14, 3, 4, 15, 6, 16, 7, 21, 15, 11, 14, 9, 12, 19, 14, 21, 22, 14, 20, 25, 16, 24
  ]

@[expose] def LWL_56_63 : List ℕ := (liftWord W_56_63).map zl

@[expose] def csL_56_63 : List (List ℕ) := chunks 1000 XZ_56_63 ++ chunks 1000 LWL_56_63
@[expose] def csR_56_63 : List (List ℕ) := [G_56_63] ++ chunks 1000 XZ_56_63

@[expose] def qL0_56_63 : List ℕ := [
    271164, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0
  ]
@[expose] def qR0_56_63 : List ℕ := [
    271164, 271164, 0
  ]

@[expose] def qL1_56_63 : List ℕ := [
    210907, 194581, 30785, 31207, 270886, 6884, 299994, 240721, 183982, 194027, 179918, 76504, 135476, 65440, 105526, 305530
  ]
@[expose] def qR1_56_63 : List ℕ := [
    210907, 111215, 305530
  ]

@[expose] def qL2_56_63 : List ℕ := [
    218125, 151953, 17654, 41861, 53715, 258709, 142278, 251277, 226549, 276534, 158100, 295799, 135646, 119012, 153489, 5604
  ]
@[expose] def qR2_56_63 : List ℕ := [
    218125, 269860, 5604
  ]

@[expose] def qL3_56_63 : List ℕ := [
    37267, 191813, 198407, 174861, 51896, 258433, 257085, 67902, 254837, 104233, 35166, 235976, 119692, 38490, 151941, 221549
  ]
@[expose] def qR3_56_63 : List ℕ := [
    37267, 165047, 221549
  ]

@[expose] def qL4_56_63 : List ℕ := [
    147623, 195453, 124272, 200209, 286440, 191642, 303970, 223120, 35988, 54523, 105033, 302594, 164363, 209552, 278349, 266275
  ]
@[expose] def qR4_56_63 : List ℕ := [
    147623, 301098, 266275
  ]

@[expose] def qL5_56_63 : List ℕ := [
    113601, 139437, 44362, 280355, 15100, 211341, 252658, 160719, 54554, 128696, 282057, 46807, 122410, 64182, 229578, 186844
  ]
@[expose] def qR5_56_63 : List ℕ := [
    113601, 196126, 186844
  ]

end CFSG.LeanEval.Ore.Fi24S3
