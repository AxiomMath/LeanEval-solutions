module

public import LeanEval.Ore.Sporadic.Fi24S3.Chunks
import CFSG.Certificates.Kernel.Common.Harness

public section

namespace CFSG.LeanEval.Ore.Fi24S3

open CFSG.Sporadic.Fi24 CFSG.LeanEval.Ore.Fi24K CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt

set_option Elab.async false
set_option maxRecDepth 100000

/-- the Fi23 word of ATLAS class `80` -/
@[expose] def W_74_80 : List ℕ := [
    0, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 1, 0, 1, 0, 1,
    1, 0, 1, 0, 0, 0, 1
  ]

/-- the Fi24' representative word (class index `74`) -/
@[expose] def G_74_80 : List ℕ := [
    22, 7, 0, 5, 7
  ]

/-- the conjugator `x · z` (chain letters) -/
@[expose] def XZ_74_80 : List ℕ := [
    0, 25, 2, 16, 0, 17, 24, 23, 4, 18, 22, 10, 20, 9, 12, 14, 25, 23, 15, 12, 16, 18, 25, 22,
    25
  ]

@[expose] def LWL_74_80 : List ℕ := (liftWord W_74_80).map zl

@[expose] def csL_74_80 : List (List ℕ) := chunks 1000 XZ_74_80 ++ chunks 1000 LWL_74_80
@[expose] def csR_74_80 : List (List ℕ) := [G_74_80] ++ chunks 1000 XZ_74_80

@[expose] def qL0_74_80 : List ℕ := [
    177324, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0
  ]
@[expose] def qR0_74_80 : List ℕ := [
    177324, 177324, 0
  ]

@[expose] def qL1_74_80 : List ℕ := [
    149375, 202309, 56484, 264836, 247883, 85120, 42351, 57817, 64962, 29245, 222164, 105526, 198211, 305530
  ]
@[expose] def qR1_74_80 : List ℕ := [
    149375, 252976, 305530
  ]

@[expose] def qL2_74_80 : List ℕ := [
    143042, 277496, 234556, 88070, 198046, 12912, 24933, 45340, 150298, 182208, 200852, 153489, 203920, 5604
  ]
@[expose] def qR2_74_80 : List ℕ := [
    143042, 148571, 5604
  ]

@[expose] def qL3_74_80 : List ℕ := [
    93402, 45285, 218677, 199756, 46415, 181719, 248824, 55605, 293766, 133747, 257660, 151941, 152373, 221549
  ]
@[expose] def qR3_74_80 : List ℕ := [
    93402, 195191, 221549
  ]

@[expose] def qL4_74_80 : List ℕ := [
    83933, 227040, 129117, 253815, 39067, 54772, 287553, 14554, 249839, 251262, 243680, 278349, 13788, 266275
  ]
@[expose] def qR4_74_80 : List ℕ := [
    83933, 266689, 266275
  ]

@[expose] def qL5_74_80 : List ℕ := [
    78176, 136888, 161595, 93077, 169715, 120003, 145756, 92715, 207325, 119865, 296986, 229578, 74360, 186844
  ]
@[expose] def qR5_74_80 : List ℕ := [
    78176, 37593, 186844
  ]

end CFSG.LeanEval.Ore.Fi24S3
