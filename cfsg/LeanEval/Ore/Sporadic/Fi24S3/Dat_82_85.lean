module

public import LeanEval.Ore.Sporadic.Fi24S3.Chunks
import CFSG.Certificates.Kernel.Common.Harness

public section

namespace CFSG.LeanEval.Ore.Fi24S3

open CFSG.Sporadic.Fi24 CFSG.LeanEval.Ore.Fi24K CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt

set_option Elab.async false
set_option maxRecDepth 100000

/-- the Fi23 word of ATLAS class `85` -/
@[expose] def W_82_85 : List ℕ := [
    0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 1, 0, 1, 1
  ]

/-- the Fi24' representative word (class index `82`) -/
@[expose] def G_82_85 : List ℕ := [
    9, 5, 5, 23, 4
  ]

/-- the conjugator `x · z` (chain letters) -/
@[expose] def XZ_82_85 : List ℕ := [
    10, 23, 7, 14, 7, 15, 8, 18, 10, 9, 21, 15, 19, 14, 24, 15, 22, 17, 20
  ]

@[expose] def LWL_82_85 : List ℕ := (liftWord W_82_85).map zl

@[expose] def csL_82_85 : List (List ℕ) := chunks 1000 XZ_82_85 ++ chunks 1000 LWL_82_85
@[expose] def csR_82_85 : List (List ℕ) := [G_82_85] ++ chunks 1000 XZ_82_85

@[expose] def qL0_82_85 : List ℕ := [
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0
  ]
@[expose] def qR0_82_85 : List ℕ := [
    0, 0, 0
  ]

@[expose] def qL1_82_85 : List ℕ := [
    282995, 225906, 15315, 171030, 280484, 231973, 90524, 297485, 167870, 305530
  ]
@[expose] def qR1_82_85 : List ℕ := [
    282995, 77497, 305530
  ]

@[expose] def qL2_82_85 : List ℕ := [
    245308, 140283, 155593, 167162, 229200, 160767, 82596, 130267, 187786, 5604
  ]
@[expose] def qR2_82_85 : List ℕ := [
    245308, 239899, 5604
  ]

@[expose] def qL3_82_85 : List ℕ := [
    33944, 287902, 117767, 147502, 252817, 4247, 123375, 35595, 152201, 221549
  ]
@[expose] def qR3_82_85 : List ℕ := [
    33944, 208027, 221549
  ]

@[expose] def qL4_82_85 : List ℕ := [
    301242, 305141, 193244, 183562, 212784, 75310, 127891, 193574, 241510, 266275
  ]
@[expose] def qR4_82_85 : List ℕ := [
    301242, 235958, 266275
  ]

@[expose] def qL5_82_85 : List ℕ := [
    204312, 298266, 205708, 227035, 255842, 55730, 188895, 59594, 50536, 186844
  ]
@[expose] def qR5_82_85 : List ℕ := [
    204312, 87807, 186844
  ]

end CFSG.LeanEval.Ore.Fi24S3
