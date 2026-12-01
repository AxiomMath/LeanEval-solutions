module

public import LeanEval.Ore.Sporadic.Fi24S3.Chunks
import CFSG.Certificates.Kernel.Common.Harness

public section

namespace CFSG.LeanEval.Ore.Fi24S3

open CFSG.Sporadic.Fi24 CFSG.LeanEval.Ore.Fi24K CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt

set_option Elab.async false
set_option maxRecDepth 100000

/-- the Fi23 word of ATLAS class `94` -/
@[expose] def W_98_94 : List ℕ := [
    0, 0, 0, 1, 0, 1, 0, 1, 1, 0, 0, 1, 1, 0, 1, 0, 1, 1, 1, 1, 1, 0, 1, 1,
    0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 1
  ]

/-- the Fi24' representative word (class index `98`) -/
@[expose] def G_98_94 : List ℕ := [
    15, 21, 17, 21, 10
  ]

/-- the conjugator `x · z` (chain letters) -/
@[expose] def XZ_98_94 : List ℕ := [
    0, 9, 0, 9, 0, 12, 10, 6, 6, 23, 13, 9, 25, 8, 12, 21, 22, 15, 15, 15, 13, 17, 22, 20,
    25
  ]

@[expose] def LWL_98_94 : List ℕ := (liftWord W_98_94).map zl

@[expose] def csL_98_94 : List (List ℕ) := chunks 1000 XZ_98_94 ++ chunks 1000 LWL_98_94
@[expose] def csR_98_94 : List (List ℕ) := [G_98_94] ++ chunks 1000 XZ_98_94

@[expose] def qL0_98_94 : List ℕ := [
    305530, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0
  ]
@[expose] def qR0_98_94 : List ℕ := [
    305530, 305530, 0
  ]

@[expose] def qL1_98_94 : List ℕ := [
    146137, 149309, 56061, 148618, 147489, 160044, 178867, 223878, 216055, 139754, 194772, 180468, 81044, 225036, 50735, 59458, 39768, 305530
  ]
@[expose] def qR1_98_94 : List ℕ := [
    146137, 104825, 305530
  ]

@[expose] def qL2_98_94 : List ℕ := [
    59136, 55624, 3506, 143158, 141679, 156593, 196488, 63901, 286003, 163373, 246102, 259104, 175580, 269496, 105035, 37243, 136474, 5604
  ]
@[expose] def qR2_98_94 : List ℕ := [
    59136, 105539, 5604
  ]

@[expose] def qL3_98_94 : List ℕ := [
    222544, 151927, 255938, 91230, 302071, 181400, 235092, 291978, 183169, 197435, 253444, 222012, 304413, 164134, 224651, 52109, 179655, 221549
  ]
@[expose] def qR3_98_94 : List ℕ := [
    222544, 167512, 221549
  ]

@[expose] def qL4_98_94 : List ℕ := [
    242152, 136328, 248108, 228408, 52932, 148955, 82121, 191706, 294957, 36026, 155842, 272180, 72514, 282353, 219950, 128923, 299985, 266275
  ]
@[expose] def qR4_98_94 : List ℕ := [
    242152, 165278, 266275
  ]

@[expose] def qL5_98_94 : List ℕ := [
    250704, 143857, 283885, 276965, 169635, 169276, 273371, 993, 268672, 181547, 51663, 15255, 32498, 45700, 17581, 55403, 121623, 186844
  ]
@[expose] def qR5_98_94 : List ℕ := [
    250704, 53312, 186844
  ]

end CFSG.LeanEval.Ore.Fi24S3
