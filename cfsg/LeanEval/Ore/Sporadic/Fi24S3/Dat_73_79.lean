module

public import LeanEval.Ore.Sporadic.Fi24S3.Chunks
import CFSG.Certificates.Kernel.Common.Harness

public section

namespace CFSG.LeanEval.Ore.Fi24S3

open CFSG.Sporadic.Fi24 CFSG.LeanEval.Ore.Fi24K CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt

set_option Elab.async false
set_option maxRecDepth 100000

/-- the Fi23 word of ATLAS class `79` -/
@[expose] def W_73_79 : List ℕ := [
    1, 1, 0, 1, 0, 1, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0,
    0, 0, 0, 1, 1, 1, 0, 1, 1, 0, 1, 0, 1, 0, 1, 0
  ]

/-- the Fi24' representative word (class index `73`) -/
@[expose] def G_73_79 : List ℕ := [
    12, 8, 19, 7, 16
  ]

/-- the conjugator `x · z` (chain letters) -/
@[expose] def XZ_73_79 : List ℕ := [
    8, 18, 25, 9, 4, 21, 25, 10, 9, 25, 16, 12, 14, 18, 15, 16, 25, 23, 25
  ]

@[expose] def LWL_73_79 : List ℕ := (liftWord W_73_79).map zl

@[expose] def csL_73_79 : List (List ℕ) := chunks 1000 XZ_73_79 ++ chunks 1000 LWL_73_79
@[expose] def csR_73_79 : List (List ℕ) := [G_73_79] ++ chunks 1000 XZ_73_79

@[expose] def qL0_73_79 : List ℕ := [
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0
  ]
@[expose] def qR0_73_79 : List ℕ := [
    0, 0, 0
  ]

@[expose] def qL1_73_79 : List ℕ := [
    272471, 111814, 84067, 229137, 232183, 264129, 79154, 14776, 188127, 294433, 21583, 441, 10753, 10012, 177999, 201546, 27799, 305530
  ]
@[expose] def qR1_73_79 : List ℕ := [
    272471, 179145, 305530
  ]

@[expose] def qL2_73_79 : List ℕ := [
    33037, 148941, 242862, 35498, 22215, 47898, 197790, 130982, 268412, 304574, 81454, 32378, 166595, 8153, 180113, 121972, 182254, 5604
  ]
@[expose] def qR2_73_79 : List ℕ := [
    33037, 148558, 5604
  ]

@[expose] def qL3_73_79 : List ℕ := [
    119295, 256318, 246855, 152924, 121219, 139247, 140613, 127632, 44357, 282782, 37193, 32024, 88152, 275362, 90266, 20807, 276065, 221549
  ]
@[expose] def qR3_73_79 : List ℕ := [
    119295, 108277, 221549
  ]

@[expose] def qL4_73_79 : List ℕ := [
    128259, 274931, 203815, 11754, 25065, 196182, 50204, 77166, 137293, 228788, 135559, 249429, 292588, 54197, 265202, 96045, 150678, 266275
  ]
@[expose] def qR4_73_79 : List ℕ := [
    128259, 48131, 266275
  ]

@[expose] def qL5_73_79 : List ℕ := [
    87952, 4613, 211466, 142622, 228100, 127137, 214898, 242096, 119693, 22966, 273796, 172940, 305096, 223173, 69027, 233073, 108278, 186844
  ]
@[expose] def qR5_73_79 : List ℕ := [
    87952, 44609, 186844
  ]

end CFSG.LeanEval.Ore.Fi24S3
