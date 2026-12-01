module

public import LeanEval.Ore.Sporadic.Fi24S3.Chunks
import CFSG.Certificates.Kernel.Common.Harness

public section

namespace CFSG.LeanEval.Ore.Fi24S3

open CFSG.Sporadic.Fi24 CFSG.LeanEval.Ore.Fi24K CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt

set_option Elab.async false
set_option maxRecDepth 100000

/-- the Fi23 word of ATLAS class `77` -/
@[expose] def W_72_77 : List ℕ := [
    0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 1, 1, 1, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 1,
    0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 0, 0, 1, 1, 0, 0
  ]

/-- the Fi24' representative word (class index `72`) -/
@[expose] def G_72_77 : List ℕ := [
    21, 4, 10, 10, 14
  ]

/-- the conjugator `x · z` (chain letters) -/
@[expose] def XZ_72_77 : List ℕ := [
    5, 8, 19, 7, 0, 25, 6, 11, 12, 5, 8, 23, 24, 10, 23, 10, 17, 15, 15, 22, 12, 15, 17, 21,
    16, 25
  ]

@[expose] def LWL_72_77 : List ℕ := (liftWord W_72_77).map zl

@[expose] def csL_72_77 : List (List ℕ) := chunks 1000 XZ_72_77 ++ chunks 1000 LWL_72_77
@[expose] def csR_72_77 : List (List ℕ) := [G_72_77] ++ chunks 1000 XZ_72_77

@[expose] def qL0_72_77 : List ℕ := [
    52750, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0
  ]
@[expose] def qR0_72_77 : List ℕ := [
    52750, 52750, 0
  ]

@[expose] def qL1_72_77 : List ℕ := [
    261060, 299914, 267389, 123075, 231013, 99863, 262074, 51197, 70975, 46073, 56453, 42744, 190328, 29471, 136087, 271528, 286897, 203027, 252295, 305530
  ]
@[expose] def qR1_72_77 : List ℕ := [
    261060, 84121, 305530
  ]

@[expose] def qL2_72_77 : List ℕ := [
    152414, 89948, 47662, 256946, 296813, 296725, 35641, 147077, 114206, 264094, 146101, 141486, 267840, 108521, 6882, 254075, 63624, 99091, 109814, 5604
  ]
@[expose] def qR2_72_77 : List ℕ := [
    152414, 163605, 5604
  ]

@[expose] def qL3_72_77 : List ℕ := [
    206975, 270188, 87540, 168194, 255261, 244875, 32912, 90414, 266128, 95988, 251235, 120241, 251235, 254093, 297982, 177228, 26650, 110833, 168674, 221549
  ]
@[expose] def qR3_72_77 : List ℕ := [
    206975, 60973, 221549
  ]

@[expose] def qL4_72_77 : List ℕ := [
    296750, 234958, 148093, 150334, 266842, 231556, 132836, 58631, 47674, 63200, 169340, 91041, 143857, 27970, 47247, 255918, 251675, 141100, 141090, 266275
  ]
@[expose] def qR4_72_77 : List ℕ := [
    296750, 93192, 266275
  ]

@[expose] def qL5_72_77 : List ℕ := [
    4867, 285523, 160304, 231731, 128608, 187725, 295912, 154898, 118609, 153117, 285253, 68783, 40458, 17799, 266582, 183717, 89143, 77473, 234238, 186844
  ]
@[expose] def qR5_72_77 : List ℕ := [
    4867, 166353, 186844
  ]

end CFSG.LeanEval.Ore.Fi24S3
