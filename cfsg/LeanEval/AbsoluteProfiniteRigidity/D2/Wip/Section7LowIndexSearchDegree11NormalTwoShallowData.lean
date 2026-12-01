module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexExplicitFrontier

@[expose] public section

/-! Branchwise shallow materialization of the normalElevenTwo candidates. -/

namespace Submission.Section7LowIndexSearch

open Submission.Section7InvolutionMatching
open Submission.Section7LowIndexModels

noncomputable section

def degreeElevenNormalTwoShallowPerm
    (values : Fin 11 → Fin 11)
    (hinvolution : ∀ i, values (values i) = i) :
    Equiv.Perm (Fin 11) where
  toFun := values
  invFun := values
  left_inv := hinvolution
  right_inv := hinvolution

def degreeElevenNormalTwoShallowBlock00 : List (Equiv.Perm (Fin 11)) :=
  [
    degreeElevenNormalTwoShallowPerm ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] (by decide),
    degreeElevenNormalTwoShallowPerm ![0, 1, 2, 4, 3, 6, 5, 7, 8, 9, 10] (by decide),
    degreeElevenNormalTwoShallowPerm ![0, 1, 2, 4, 3, 7, 6, 5, 8, 9, 10] (by decide),
    degreeElevenNormalTwoShallowPerm ![0, 1, 2, 4, 3, 8, 6, 7, 5, 9, 10] (by decide),
    degreeElevenNormalTwoShallowPerm ![0, 1, 2, 4, 3, 9, 6, 7, 8, 5, 10] (by decide),
    degreeElevenNormalTwoShallowPerm ![0, 1, 2, 4, 3, 10, 6, 7, 8, 9, 5] (by decide),
    degreeElevenNormalTwoShallowPerm ![0, 1, 2, 5, 6, 3, 4, 7, 8, 9, 10] (by decide),
    degreeElevenNormalTwoShallowPerm ![0, 1, 2, 5, 7, 3, 6, 4, 8, 9, 10] (by decide)
  ]

def degreeElevenNormalTwoShallowBlock01 : List (Equiv.Perm (Fin 11)) :=
  [
    degreeElevenNormalTwoShallowPerm ![0, 1, 2, 5, 8, 3, 6, 7, 4, 9, 10] (by decide),
    degreeElevenNormalTwoShallowPerm ![0, 1, 2, 5, 9, 3, 6, 7, 8, 4, 10] (by decide),
    degreeElevenNormalTwoShallowPerm ![0, 1, 2, 5, 10, 3, 6, 7, 8, 9, 4] (by decide),
    degreeElevenNormalTwoShallowPerm ![0, 1, 2, 6, 5, 4, 3, 7, 8, 9, 10] (by decide),
    degreeElevenNormalTwoShallowPerm ![0, 1, 2, 7, 5, 4, 6, 3, 8, 9, 10] (by decide),
    degreeElevenNormalTwoShallowPerm ![0, 1, 2, 8, 5, 4, 6, 7, 3, 9, 10] (by decide),
    degreeElevenNormalTwoShallowPerm ![0, 1, 2, 9, 5, 4, 6, 7, 8, 3, 10] (by decide),
    degreeElevenNormalTwoShallowPerm ![0, 1, 2, 10, 5, 4, 6, 7, 8, 9, 3] (by decide)
  ]

def degreeElevenNormalTwoShallowBlock02 : List (Equiv.Perm (Fin 11)) :=
  [
    degreeElevenNormalTwoShallowPerm ![0, 3, 4, 1, 2, 5, 6, 7, 8, 9, 10] (by decide)
  ]

def degreeElevenNormalTwoShallowBlock03 : List (Equiv.Perm (Fin 11)) :=
  [
    degreeElevenNormalTwoShallowPerm ![0, 4, 5, 3, 1, 2, 6, 7, 8, 9, 10] (by decide)
  ]

def degreeElevenNormalTwoShallowBlock04 : List (Equiv.Perm (Fin 11)) :=
  [
    degreeElevenNormalTwoShallowPerm ![0, 5, 3, 2, 4, 1, 6, 7, 8, 9, 10] (by decide)
  ]

def degreeElevenNormalTwoShallowBlock05 : List (Equiv.Perm (Fin 11)) :=
  [
    degreeElevenNormalTwoShallowPerm ![1, 0, 6, 3, 4, 5, 2, 7, 8, 9, 10] (by decide),
    degreeElevenNormalTwoShallowPerm ![1, 0, 6, 4, 3, 7, 2, 5, 8, 9, 10] (by decide),
    degreeElevenNormalTwoShallowPerm ![1, 0, 6, 4, 3, 8, 2, 7, 5, 9, 10] (by decide),
    degreeElevenNormalTwoShallowPerm ![1, 0, 6, 4, 3, 9, 2, 7, 8, 5, 10] (by decide),
    degreeElevenNormalTwoShallowPerm ![1, 0, 6, 4, 3, 10, 2, 7, 8, 9, 5] (by decide),
    degreeElevenNormalTwoShallowPerm ![1, 0, 6, 5, 7, 3, 2, 4, 8, 9, 10] (by decide),
    degreeElevenNormalTwoShallowPerm ![1, 0, 6, 5, 8, 3, 2, 7, 4, 9, 10] (by decide),
    degreeElevenNormalTwoShallowPerm ![1, 0, 6, 5, 9, 3, 2, 7, 8, 4, 10] (by decide)
  ]

def degreeElevenNormalTwoShallowBlock06 : List (Equiv.Perm (Fin 11)) :=
  [
    degreeElevenNormalTwoShallowPerm ![1, 0, 6, 5, 10, 3, 2, 7, 8, 9, 4] (by decide),
    degreeElevenNormalTwoShallowPerm ![1, 0, 6, 7, 5, 4, 2, 3, 8, 9, 10] (by decide),
    degreeElevenNormalTwoShallowPerm ![1, 0, 6, 8, 5, 4, 2, 7, 3, 9, 10] (by decide),
    degreeElevenNormalTwoShallowPerm ![1, 0, 6, 9, 5, 4, 2, 7, 8, 3, 10] (by decide),
    degreeElevenNormalTwoShallowPerm ![1, 0, 6, 10, 5, 4, 2, 7, 8, 9, 3] (by decide)
  ]

def degreeElevenNormalTwoShallowBlock07 : List (Equiv.Perm (Fin 11)) :=
  [
    degreeElevenNormalTwoShallowPerm ![1, 0, 7, 3, 4, 5, 6, 2, 8, 9, 10] (by decide),
    degreeElevenNormalTwoShallowPerm ![1, 0, 7, 4, 3, 6, 5, 2, 8, 9, 10] (by decide),
    degreeElevenNormalTwoShallowPerm ![1, 0, 7, 4, 3, 8, 6, 2, 5, 9, 10] (by decide),
    degreeElevenNormalTwoShallowPerm ![1, 0, 7, 4, 3, 9, 6, 2, 8, 5, 10] (by decide),
    degreeElevenNormalTwoShallowPerm ![1, 0, 7, 4, 3, 10, 6, 2, 8, 9, 5] (by decide),
    degreeElevenNormalTwoShallowPerm ![1, 0, 7, 5, 6, 3, 4, 2, 8, 9, 10] (by decide),
    degreeElevenNormalTwoShallowPerm ![1, 0, 7, 5, 8, 3, 6, 2, 4, 9, 10] (by decide),
    degreeElevenNormalTwoShallowPerm ![1, 0, 7, 5, 9, 3, 6, 2, 8, 4, 10] (by decide)
  ]

def degreeElevenNormalTwoShallowBlock08 : List (Equiv.Perm (Fin 11)) :=
  [
    degreeElevenNormalTwoShallowPerm ![1, 0, 7, 5, 10, 3, 6, 2, 8, 9, 4] (by decide),
    degreeElevenNormalTwoShallowPerm ![1, 0, 7, 6, 5, 4, 3, 2, 8, 9, 10] (by decide),
    degreeElevenNormalTwoShallowPerm ![1, 0, 7, 8, 5, 4, 6, 2, 3, 9, 10] (by decide),
    degreeElevenNormalTwoShallowPerm ![1, 0, 7, 9, 5, 4, 6, 2, 8, 3, 10] (by decide),
    degreeElevenNormalTwoShallowPerm ![1, 0, 7, 10, 5, 4, 6, 2, 8, 9, 3] (by decide)
  ]

def degreeElevenNormalTwoShallowBlock09 : List (Equiv.Perm (Fin 11)) :=
  [
    degreeElevenNormalTwoShallowPerm ![1, 0, 8, 3, 4, 5, 6, 7, 2, 9, 10] (by decide),
    degreeElevenNormalTwoShallowPerm ![1, 0, 8, 4, 3, 6, 5, 7, 2, 9, 10] (by decide),
    degreeElevenNormalTwoShallowPerm ![1, 0, 8, 4, 3, 7, 6, 5, 2, 9, 10] (by decide),
    degreeElevenNormalTwoShallowPerm ![1, 0, 8, 4, 3, 9, 6, 7, 2, 5, 10] (by decide),
    degreeElevenNormalTwoShallowPerm ![1, 0, 8, 4, 3, 10, 6, 7, 2, 9, 5] (by decide),
    degreeElevenNormalTwoShallowPerm ![1, 0, 8, 5, 6, 3, 4, 7, 2, 9, 10] (by decide),
    degreeElevenNormalTwoShallowPerm ![1, 0, 8, 5, 7, 3, 6, 4, 2, 9, 10] (by decide),
    degreeElevenNormalTwoShallowPerm ![1, 0, 8, 5, 9, 3, 6, 7, 2, 4, 10] (by decide)
  ]

def degreeElevenNormalTwoShallowBlock10 : List (Equiv.Perm (Fin 11)) :=
  [
    degreeElevenNormalTwoShallowPerm ![1, 0, 8, 5, 10, 3, 6, 7, 2, 9, 4] (by decide),
    degreeElevenNormalTwoShallowPerm ![1, 0, 8, 6, 5, 4, 3, 7, 2, 9, 10] (by decide),
    degreeElevenNormalTwoShallowPerm ![1, 0, 8, 7, 5, 4, 6, 3, 2, 9, 10] (by decide),
    degreeElevenNormalTwoShallowPerm ![1, 0, 8, 9, 5, 4, 6, 7, 2, 3, 10] (by decide),
    degreeElevenNormalTwoShallowPerm ![1, 0, 8, 10, 5, 4, 6, 7, 2, 9, 3] (by decide)
  ]

def degreeElevenNormalTwoShallowBlock11 : List (Equiv.Perm (Fin 11)) :=
  [
    degreeElevenNormalTwoShallowPerm ![1, 0, 9, 3, 4, 5, 6, 7, 8, 2, 10] (by decide),
    degreeElevenNormalTwoShallowPerm ![1, 0, 9, 4, 3, 6, 5, 7, 8, 2, 10] (by decide),
    degreeElevenNormalTwoShallowPerm ![1, 0, 9, 4, 3, 7, 6, 5, 8, 2, 10] (by decide),
    degreeElevenNormalTwoShallowPerm ![1, 0, 9, 4, 3, 8, 6, 7, 5, 2, 10] (by decide),
    degreeElevenNormalTwoShallowPerm ![1, 0, 9, 4, 3, 10, 6, 7, 8, 2, 5] (by decide),
    degreeElevenNormalTwoShallowPerm ![1, 0, 9, 5, 6, 3, 4, 7, 8, 2, 10] (by decide),
    degreeElevenNormalTwoShallowPerm ![1, 0, 9, 5, 7, 3, 6, 4, 8, 2, 10] (by decide),
    degreeElevenNormalTwoShallowPerm ![1, 0, 9, 5, 8, 3, 6, 7, 4, 2, 10] (by decide)
  ]

def degreeElevenNormalTwoShallowBlock12 : List (Equiv.Perm (Fin 11)) :=
  [
    degreeElevenNormalTwoShallowPerm ![1, 0, 9, 5, 10, 3, 6, 7, 8, 2, 4] (by decide),
    degreeElevenNormalTwoShallowPerm ![1, 0, 9, 6, 5, 4, 3, 7, 8, 2, 10] (by decide),
    degreeElevenNormalTwoShallowPerm ![1, 0, 9, 7, 5, 4, 6, 3, 8, 2, 10] (by decide),
    degreeElevenNormalTwoShallowPerm ![1, 0, 9, 8, 5, 4, 6, 7, 3, 2, 10] (by decide),
    degreeElevenNormalTwoShallowPerm ![1, 0, 9, 10, 5, 4, 6, 7, 8, 2, 3] (by decide)
  ]

def degreeElevenNormalTwoShallowBlock13 : List (Equiv.Perm (Fin 11)) :=
  [
    degreeElevenNormalTwoShallowPerm ![1, 0, 10, 3, 4, 5, 6, 7, 8, 9, 2] (by decide),
    degreeElevenNormalTwoShallowPerm ![1, 0, 10, 4, 3, 6, 5, 7, 8, 9, 2] (by decide),
    degreeElevenNormalTwoShallowPerm ![1, 0, 10, 4, 3, 7, 6, 5, 8, 9, 2] (by decide),
    degreeElevenNormalTwoShallowPerm ![1, 0, 10, 4, 3, 8, 6, 7, 5, 9, 2] (by decide),
    degreeElevenNormalTwoShallowPerm ![1, 0, 10, 4, 3, 9, 6, 7, 8, 5, 2] (by decide),
    degreeElevenNormalTwoShallowPerm ![1, 0, 10, 5, 6, 3, 4, 7, 8, 9, 2] (by decide),
    degreeElevenNormalTwoShallowPerm ![1, 0, 10, 5, 7, 3, 6, 4, 8, 9, 2] (by decide),
    degreeElevenNormalTwoShallowPerm ![1, 0, 10, 5, 8, 3, 6, 7, 4, 9, 2] (by decide)
  ]

def degreeElevenNormalTwoShallowBlock14 : List (Equiv.Perm (Fin 11)) :=
  [
    degreeElevenNormalTwoShallowPerm ![1, 0, 10, 5, 9, 3, 6, 7, 8, 4, 2] (by decide),
    degreeElevenNormalTwoShallowPerm ![1, 0, 10, 6, 5, 4, 3, 7, 8, 9, 2] (by decide),
    degreeElevenNormalTwoShallowPerm ![1, 0, 10, 7, 5, 4, 6, 3, 8, 9, 2] (by decide),
    degreeElevenNormalTwoShallowPerm ![1, 0, 10, 8, 5, 4, 6, 7, 3, 9, 2] (by decide),
    degreeElevenNormalTwoShallowPerm ![1, 0, 10, 9, 5, 4, 6, 7, 8, 3, 2] (by decide)
  ]

def degreeElevenNormalTwoShallowBlock15 : List (Equiv.Perm (Fin 11)) :=
  [
    degreeElevenNormalTwoShallowPerm ![2, 6, 0, 3, 4, 5, 1, 7, 8, 9, 10] (by decide),
    degreeElevenNormalTwoShallowPerm ![2, 6, 0, 4, 3, 7, 1, 5, 8, 9, 10] (by decide),
    degreeElevenNormalTwoShallowPerm ![2, 6, 0, 4, 3, 8, 1, 7, 5, 9, 10] (by decide),
    degreeElevenNormalTwoShallowPerm ![2, 6, 0, 4, 3, 9, 1, 7, 8, 5, 10] (by decide),
    degreeElevenNormalTwoShallowPerm ![2, 6, 0, 4, 3, 10, 1, 7, 8, 9, 5] (by decide),
    degreeElevenNormalTwoShallowPerm ![2, 6, 0, 5, 7, 3, 1, 4, 8, 9, 10] (by decide),
    degreeElevenNormalTwoShallowPerm ![2, 6, 0, 5, 8, 3, 1, 7, 4, 9, 10] (by decide),
    degreeElevenNormalTwoShallowPerm ![2, 6, 0, 5, 9, 3, 1, 7, 8, 4, 10] (by decide)
  ]

def degreeElevenNormalTwoShallowBlock16 : List (Equiv.Perm (Fin 11)) :=
  [
    degreeElevenNormalTwoShallowPerm ![2, 6, 0, 5, 10, 3, 1, 7, 8, 9, 4] (by decide),
    degreeElevenNormalTwoShallowPerm ![2, 6, 0, 7, 5, 4, 1, 3, 8, 9, 10] (by decide),
    degreeElevenNormalTwoShallowPerm ![2, 6, 0, 8, 5, 4, 1, 7, 3, 9, 10] (by decide),
    degreeElevenNormalTwoShallowPerm ![2, 6, 0, 9, 5, 4, 1, 7, 8, 3, 10] (by decide),
    degreeElevenNormalTwoShallowPerm ![2, 6, 0, 10, 5, 4, 1, 7, 8, 9, 3] (by decide)
  ]

def degreeElevenNormalTwoShallowBlock17 : List (Equiv.Perm (Fin 11)) :=
  [
    degreeElevenNormalTwoShallowPerm ![2, 7, 0, 3, 4, 5, 6, 1, 8, 9, 10] (by decide),
    degreeElevenNormalTwoShallowPerm ![2, 7, 0, 4, 3, 6, 5, 1, 8, 9, 10] (by decide),
    degreeElevenNormalTwoShallowPerm ![2, 7, 0, 4, 3, 8, 6, 1, 5, 9, 10] (by decide),
    degreeElevenNormalTwoShallowPerm ![2, 7, 0, 4, 3, 9, 6, 1, 8, 5, 10] (by decide),
    degreeElevenNormalTwoShallowPerm ![2, 7, 0, 4, 3, 10, 6, 1, 8, 9, 5] (by decide),
    degreeElevenNormalTwoShallowPerm ![2, 7, 0, 5, 6, 3, 4, 1, 8, 9, 10] (by decide),
    degreeElevenNormalTwoShallowPerm ![2, 7, 0, 5, 8, 3, 6, 1, 4, 9, 10] (by decide),
    degreeElevenNormalTwoShallowPerm ![2, 7, 0, 5, 9, 3, 6, 1, 8, 4, 10] (by decide)
  ]

def degreeElevenNormalTwoShallowBlock18 : List (Equiv.Perm (Fin 11)) :=
  [
    degreeElevenNormalTwoShallowPerm ![2, 7, 0, 5, 10, 3, 6, 1, 8, 9, 4] (by decide),
    degreeElevenNormalTwoShallowPerm ![2, 7, 0, 6, 5, 4, 3, 1, 8, 9, 10] (by decide),
    degreeElevenNormalTwoShallowPerm ![2, 7, 0, 8, 5, 4, 6, 1, 3, 9, 10] (by decide),
    degreeElevenNormalTwoShallowPerm ![2, 7, 0, 9, 5, 4, 6, 1, 8, 3, 10] (by decide),
    degreeElevenNormalTwoShallowPerm ![2, 7, 0, 10, 5, 4, 6, 1, 8, 9, 3] (by decide)
  ]

def degreeElevenNormalTwoShallowBlock19 : List (Equiv.Perm (Fin 11)) :=
  [
    degreeElevenNormalTwoShallowPerm ![2, 8, 0, 3, 4, 5, 6, 7, 1, 9, 10] (by decide),
    degreeElevenNormalTwoShallowPerm ![2, 8, 0, 4, 3, 6, 5, 7, 1, 9, 10] (by decide),
    degreeElevenNormalTwoShallowPerm ![2, 8, 0, 4, 3, 7, 6, 5, 1, 9, 10] (by decide),
    degreeElevenNormalTwoShallowPerm ![2, 8, 0, 4, 3, 9, 6, 7, 1, 5, 10] (by decide),
    degreeElevenNormalTwoShallowPerm ![2, 8, 0, 4, 3, 10, 6, 7, 1, 9, 5] (by decide),
    degreeElevenNormalTwoShallowPerm ![2, 8, 0, 5, 6, 3, 4, 7, 1, 9, 10] (by decide),
    degreeElevenNormalTwoShallowPerm ![2, 8, 0, 5, 7, 3, 6, 4, 1, 9, 10] (by decide),
    degreeElevenNormalTwoShallowPerm ![2, 8, 0, 5, 9, 3, 6, 7, 1, 4, 10] (by decide)
  ]

def degreeElevenNormalTwoShallowBlock20 : List (Equiv.Perm (Fin 11)) :=
  [
    degreeElevenNormalTwoShallowPerm ![2, 8, 0, 5, 10, 3, 6, 7, 1, 9, 4] (by decide),
    degreeElevenNormalTwoShallowPerm ![2, 8, 0, 6, 5, 4, 3, 7, 1, 9, 10] (by decide),
    degreeElevenNormalTwoShallowPerm ![2, 8, 0, 7, 5, 4, 6, 3, 1, 9, 10] (by decide),
    degreeElevenNormalTwoShallowPerm ![2, 8, 0, 9, 5, 4, 6, 7, 1, 3, 10] (by decide),
    degreeElevenNormalTwoShallowPerm ![2, 8, 0, 10, 5, 4, 6, 7, 1, 9, 3] (by decide)
  ]

def degreeElevenNormalTwoShallowBlock21 : List (Equiv.Perm (Fin 11)) :=
  [
    degreeElevenNormalTwoShallowPerm ![2, 9, 0, 3, 4, 5, 6, 7, 8, 1, 10] (by decide),
    degreeElevenNormalTwoShallowPerm ![2, 9, 0, 4, 3, 6, 5, 7, 8, 1, 10] (by decide),
    degreeElevenNormalTwoShallowPerm ![2, 9, 0, 4, 3, 7, 6, 5, 8, 1, 10] (by decide),
    degreeElevenNormalTwoShallowPerm ![2, 9, 0, 4, 3, 8, 6, 7, 5, 1, 10] (by decide),
    degreeElevenNormalTwoShallowPerm ![2, 9, 0, 4, 3, 10, 6, 7, 8, 1, 5] (by decide),
    degreeElevenNormalTwoShallowPerm ![2, 9, 0, 5, 6, 3, 4, 7, 8, 1, 10] (by decide),
    degreeElevenNormalTwoShallowPerm ![2, 9, 0, 5, 7, 3, 6, 4, 8, 1, 10] (by decide),
    degreeElevenNormalTwoShallowPerm ![2, 9, 0, 5, 8, 3, 6, 7, 4, 1, 10] (by decide)
  ]

def degreeElevenNormalTwoShallowBlock22 : List (Equiv.Perm (Fin 11)) :=
  [
    degreeElevenNormalTwoShallowPerm ![2, 9, 0, 5, 10, 3, 6, 7, 8, 1, 4] (by decide),
    degreeElevenNormalTwoShallowPerm ![2, 9, 0, 6, 5, 4, 3, 7, 8, 1, 10] (by decide),
    degreeElevenNormalTwoShallowPerm ![2, 9, 0, 7, 5, 4, 6, 3, 8, 1, 10] (by decide),
    degreeElevenNormalTwoShallowPerm ![2, 9, 0, 8, 5, 4, 6, 7, 3, 1, 10] (by decide),
    degreeElevenNormalTwoShallowPerm ![2, 9, 0, 10, 5, 4, 6, 7, 8, 1, 3] (by decide)
  ]

def degreeElevenNormalTwoShallowBlock23 : List (Equiv.Perm (Fin 11)) :=
  [
    degreeElevenNormalTwoShallowPerm ![2, 10, 0, 3, 4, 5, 6, 7, 8, 9, 1] (by decide),
    degreeElevenNormalTwoShallowPerm ![2, 10, 0, 4, 3, 6, 5, 7, 8, 9, 1] (by decide),
    degreeElevenNormalTwoShallowPerm ![2, 10, 0, 4, 3, 7, 6, 5, 8, 9, 1] (by decide),
    degreeElevenNormalTwoShallowPerm ![2, 10, 0, 4, 3, 8, 6, 7, 5, 9, 1] (by decide),
    degreeElevenNormalTwoShallowPerm ![2, 10, 0, 4, 3, 9, 6, 7, 8, 5, 1] (by decide),
    degreeElevenNormalTwoShallowPerm ![2, 10, 0, 5, 6, 3, 4, 7, 8, 9, 1] (by decide),
    degreeElevenNormalTwoShallowPerm ![2, 10, 0, 5, 7, 3, 6, 4, 8, 9, 1] (by decide),
    degreeElevenNormalTwoShallowPerm ![2, 10, 0, 5, 8, 3, 6, 7, 4, 9, 1] (by decide)
  ]

def degreeElevenNormalTwoShallowBlock24 : List (Equiv.Perm (Fin 11)) :=
  [
    degreeElevenNormalTwoShallowPerm ![2, 10, 0, 5, 9, 3, 6, 7, 8, 4, 1] (by decide),
    degreeElevenNormalTwoShallowPerm ![2, 10, 0, 6, 5, 4, 3, 7, 8, 9, 1] (by decide),
    degreeElevenNormalTwoShallowPerm ![2, 10, 0, 7, 5, 4, 6, 3, 8, 9, 1] (by decide),
    degreeElevenNormalTwoShallowPerm ![2, 10, 0, 8, 5, 4, 6, 7, 3, 9, 1] (by decide),
    degreeElevenNormalTwoShallowPerm ![2, 10, 0, 9, 5, 4, 6, 7, 8, 3, 1] (by decide)
  ]

def degreeElevenNormalTwoShallowBlock25 : List (Equiv.Perm (Fin 11)) :=
  [
    degreeElevenNormalTwoShallowPerm ![3, 1, 5, 0, 4, 2, 6, 7, 8, 9, 10] (by decide)
  ]

def degreeElevenNormalTwoShallowBlock26 : List (Equiv.Perm (Fin 11)) :=
  [
    degreeElevenNormalTwoShallowPerm ![3, 4, 2, 0, 1, 5, 6, 7, 8, 9, 10] (by decide)
  ]

def degreeElevenNormalTwoShallowBlock27 : List (Equiv.Perm (Fin 11)) :=
  [
    degreeElevenNormalTwoShallowPerm ![4, 1, 3, 2, 0, 5, 6, 7, 8, 9, 10] (by decide)
  ]

def degreeElevenNormalTwoShallowBlock28 : List (Equiv.Perm (Fin 11)) :=
  [
    degreeElevenNormalTwoShallowPerm ![4, 5, 2, 3, 0, 1, 6, 7, 8, 9, 10] (by decide)
  ]

def degreeElevenNormalTwoShallowBlock29 : List (Equiv.Perm (Fin 11)) :=
  [
    degreeElevenNormalTwoShallowPerm ![5, 1, 4, 3, 2, 0, 6, 7, 8, 9, 10] (by decide)
  ]

def degreeElevenNormalTwoShallowBlock30 : List (Equiv.Perm (Fin 11)) :=
  [
    degreeElevenNormalTwoShallowPerm ![5, 3, 2, 1, 4, 0, 6, 7, 8, 9, 10] (by decide)
  ]

def degreeElevenNormalTwoShallowBlock31 : List (Equiv.Perm (Fin 11)) :=
  [
    degreeElevenNormalTwoShallowPerm ![6, 2, 1, 3, 4, 5, 0, 7, 8, 9, 10] (by decide),
    degreeElevenNormalTwoShallowPerm ![6, 2, 1, 4, 3, 7, 0, 5, 8, 9, 10] (by decide),
    degreeElevenNormalTwoShallowPerm ![6, 2, 1, 4, 3, 8, 0, 7, 5, 9, 10] (by decide),
    degreeElevenNormalTwoShallowPerm ![6, 2, 1, 4, 3, 9, 0, 7, 8, 5, 10] (by decide),
    degreeElevenNormalTwoShallowPerm ![6, 2, 1, 4, 3, 10, 0, 7, 8, 9, 5] (by decide),
    degreeElevenNormalTwoShallowPerm ![6, 2, 1, 5, 7, 3, 0, 4, 8, 9, 10] (by decide),
    degreeElevenNormalTwoShallowPerm ![6, 2, 1, 5, 8, 3, 0, 7, 4, 9, 10] (by decide),
    degreeElevenNormalTwoShallowPerm ![6, 2, 1, 5, 9, 3, 0, 7, 8, 4, 10] (by decide)
  ]

def degreeElevenNormalTwoShallowBlock32 : List (Equiv.Perm (Fin 11)) :=
  [
    degreeElevenNormalTwoShallowPerm ![6, 2, 1, 5, 10, 3, 0, 7, 8, 9, 4] (by decide),
    degreeElevenNormalTwoShallowPerm ![6, 2, 1, 7, 5, 4, 0, 3, 8, 9, 10] (by decide),
    degreeElevenNormalTwoShallowPerm ![6, 2, 1, 8, 5, 4, 0, 7, 3, 9, 10] (by decide),
    degreeElevenNormalTwoShallowPerm ![6, 2, 1, 9, 5, 4, 0, 7, 8, 3, 10] (by decide),
    degreeElevenNormalTwoShallowPerm ![6, 2, 1, 10, 5, 4, 0, 7, 8, 9, 3] (by decide)
  ]

def degreeElevenNormalTwoShallowBlock33 : List (Equiv.Perm (Fin 11)) :=
  [
    degreeElevenNormalTwoShallowPerm ![7, 2, 1, 3, 4, 5, 6, 0, 8, 9, 10] (by decide),
    degreeElevenNormalTwoShallowPerm ![7, 2, 1, 4, 3, 6, 5, 0, 8, 9, 10] (by decide),
    degreeElevenNormalTwoShallowPerm ![7, 2, 1, 4, 3, 8, 6, 0, 5, 9, 10] (by decide),
    degreeElevenNormalTwoShallowPerm ![7, 2, 1, 4, 3, 9, 6, 0, 8, 5, 10] (by decide),
    degreeElevenNormalTwoShallowPerm ![7, 2, 1, 4, 3, 10, 6, 0, 8, 9, 5] (by decide),
    degreeElevenNormalTwoShallowPerm ![7, 2, 1, 5, 6, 3, 4, 0, 8, 9, 10] (by decide),
    degreeElevenNormalTwoShallowPerm ![7, 2, 1, 5, 8, 3, 6, 0, 4, 9, 10] (by decide),
    degreeElevenNormalTwoShallowPerm ![7, 2, 1, 5, 9, 3, 6, 0, 8, 4, 10] (by decide)
  ]

def degreeElevenNormalTwoShallowBlock34 : List (Equiv.Perm (Fin 11)) :=
  [
    degreeElevenNormalTwoShallowPerm ![7, 2, 1, 5, 10, 3, 6, 0, 8, 9, 4] (by decide),
    degreeElevenNormalTwoShallowPerm ![7, 2, 1, 6, 5, 4, 3, 0, 8, 9, 10] (by decide),
    degreeElevenNormalTwoShallowPerm ![7, 2, 1, 8, 5, 4, 6, 0, 3, 9, 10] (by decide),
    degreeElevenNormalTwoShallowPerm ![7, 2, 1, 9, 5, 4, 6, 0, 8, 3, 10] (by decide),
    degreeElevenNormalTwoShallowPerm ![7, 2, 1, 10, 5, 4, 6, 0, 8, 9, 3] (by decide)
  ]

def degreeElevenNormalTwoShallowBlock35 : List (Equiv.Perm (Fin 11)) :=
  [
    degreeElevenNormalTwoShallowPerm ![8, 2, 1, 3, 4, 5, 6, 7, 0, 9, 10] (by decide),
    degreeElevenNormalTwoShallowPerm ![8, 2, 1, 4, 3, 6, 5, 7, 0, 9, 10] (by decide),
    degreeElevenNormalTwoShallowPerm ![8, 2, 1, 4, 3, 7, 6, 5, 0, 9, 10] (by decide),
    degreeElevenNormalTwoShallowPerm ![8, 2, 1, 4, 3, 9, 6, 7, 0, 5, 10] (by decide),
    degreeElevenNormalTwoShallowPerm ![8, 2, 1, 4, 3, 10, 6, 7, 0, 9, 5] (by decide),
    degreeElevenNormalTwoShallowPerm ![8, 2, 1, 5, 6, 3, 4, 7, 0, 9, 10] (by decide),
    degreeElevenNormalTwoShallowPerm ![8, 2, 1, 5, 7, 3, 6, 4, 0, 9, 10] (by decide),
    degreeElevenNormalTwoShallowPerm ![8, 2, 1, 5, 9, 3, 6, 7, 0, 4, 10] (by decide)
  ]

def degreeElevenNormalTwoShallowBlock36 : List (Equiv.Perm (Fin 11)) :=
  [
    degreeElevenNormalTwoShallowPerm ![8, 2, 1, 5, 10, 3, 6, 7, 0, 9, 4] (by decide),
    degreeElevenNormalTwoShallowPerm ![8, 2, 1, 6, 5, 4, 3, 7, 0, 9, 10] (by decide),
    degreeElevenNormalTwoShallowPerm ![8, 2, 1, 7, 5, 4, 6, 3, 0, 9, 10] (by decide),
    degreeElevenNormalTwoShallowPerm ![8, 2, 1, 9, 5, 4, 6, 7, 0, 3, 10] (by decide),
    degreeElevenNormalTwoShallowPerm ![8, 2, 1, 10, 5, 4, 6, 7, 0, 9, 3] (by decide)
  ]

def degreeElevenNormalTwoShallowBlock37 : List (Equiv.Perm (Fin 11)) :=
  [
    degreeElevenNormalTwoShallowPerm ![9, 2, 1, 3, 4, 5, 6, 7, 8, 0, 10] (by decide),
    degreeElevenNormalTwoShallowPerm ![9, 2, 1, 4, 3, 6, 5, 7, 8, 0, 10] (by decide),
    degreeElevenNormalTwoShallowPerm ![9, 2, 1, 4, 3, 7, 6, 5, 8, 0, 10] (by decide),
    degreeElevenNormalTwoShallowPerm ![9, 2, 1, 4, 3, 8, 6, 7, 5, 0, 10] (by decide),
    degreeElevenNormalTwoShallowPerm ![9, 2, 1, 4, 3, 10, 6, 7, 8, 0, 5] (by decide),
    degreeElevenNormalTwoShallowPerm ![9, 2, 1, 5, 6, 3, 4, 7, 8, 0, 10] (by decide),
    degreeElevenNormalTwoShallowPerm ![9, 2, 1, 5, 7, 3, 6, 4, 8, 0, 10] (by decide),
    degreeElevenNormalTwoShallowPerm ![9, 2, 1, 5, 8, 3, 6, 7, 4, 0, 10] (by decide)
  ]

def degreeElevenNormalTwoShallowBlock38 : List (Equiv.Perm (Fin 11)) :=
  [
    degreeElevenNormalTwoShallowPerm ![9, 2, 1, 5, 10, 3, 6, 7, 8, 0, 4] (by decide),
    degreeElevenNormalTwoShallowPerm ![9, 2, 1, 6, 5, 4, 3, 7, 8, 0, 10] (by decide),
    degreeElevenNormalTwoShallowPerm ![9, 2, 1, 7, 5, 4, 6, 3, 8, 0, 10] (by decide),
    degreeElevenNormalTwoShallowPerm ![9, 2, 1, 8, 5, 4, 6, 7, 3, 0, 10] (by decide),
    degreeElevenNormalTwoShallowPerm ![9, 2, 1, 10, 5, 4, 6, 7, 8, 0, 3] (by decide)
  ]

def degreeElevenNormalTwoShallowBlock39 : List (Equiv.Perm (Fin 11)) :=
  [
    degreeElevenNormalTwoShallowPerm ![10, 2, 1, 3, 4, 5, 6, 7, 8, 9, 0] (by decide),
    degreeElevenNormalTwoShallowPerm ![10, 2, 1, 4, 3, 6, 5, 7, 8, 9, 0] (by decide),
    degreeElevenNormalTwoShallowPerm ![10, 2, 1, 4, 3, 7, 6, 5, 8, 9, 0] (by decide),
    degreeElevenNormalTwoShallowPerm ![10, 2, 1, 4, 3, 8, 6, 7, 5, 9, 0] (by decide),
    degreeElevenNormalTwoShallowPerm ![10, 2, 1, 4, 3, 9, 6, 7, 8, 5, 0] (by decide),
    degreeElevenNormalTwoShallowPerm ![10, 2, 1, 5, 6, 3, 4, 7, 8, 9, 0] (by decide),
    degreeElevenNormalTwoShallowPerm ![10, 2, 1, 5, 7, 3, 6, 4, 8, 9, 0] (by decide),
    degreeElevenNormalTwoShallowPerm ![10, 2, 1, 5, 8, 3, 6, 7, 4, 9, 0] (by decide)
  ]

def degreeElevenNormalTwoShallowBlock40 : List (Equiv.Perm (Fin 11)) :=
  [
    degreeElevenNormalTwoShallowPerm ![10, 2, 1, 5, 9, 3, 6, 7, 8, 4, 0] (by decide),
    degreeElevenNormalTwoShallowPerm ![10, 2, 1, 6, 5, 4, 3, 7, 8, 9, 0] (by decide),
    degreeElevenNormalTwoShallowPerm ![10, 2, 1, 7, 5, 4, 6, 3, 8, 9, 0] (by decide),
    degreeElevenNormalTwoShallowPerm ![10, 2, 1, 8, 5, 4, 6, 7, 3, 9, 0] (by decide),
    degreeElevenNormalTwoShallowPerm ![10, 2, 1, 9, 5, 4, 6, 7, 8, 3, 0] (by decide)
  ]

def degreeElevenNormalTwoShallowBlocks :
    Fin 41 → List (Equiv.Perm (Fin 11)) :=
  ![
    degreeElevenNormalTwoShallowBlock00,
    degreeElevenNormalTwoShallowBlock01,
    degreeElevenNormalTwoShallowBlock02,
    degreeElevenNormalTwoShallowBlock03,
    degreeElevenNormalTwoShallowBlock04,
    degreeElevenNormalTwoShallowBlock05,
    degreeElevenNormalTwoShallowBlock06,
    degreeElevenNormalTwoShallowBlock07,
    degreeElevenNormalTwoShallowBlock08,
    degreeElevenNormalTwoShallowBlock09,
    degreeElevenNormalTwoShallowBlock10,
    degreeElevenNormalTwoShallowBlock11,
    degreeElevenNormalTwoShallowBlock12,
    degreeElevenNormalTwoShallowBlock13,
    degreeElevenNormalTwoShallowBlock14,
    degreeElevenNormalTwoShallowBlock15,
    degreeElevenNormalTwoShallowBlock16,
    degreeElevenNormalTwoShallowBlock17,
    degreeElevenNormalTwoShallowBlock18,
    degreeElevenNormalTwoShallowBlock19,
    degreeElevenNormalTwoShallowBlock20,
    degreeElevenNormalTwoShallowBlock21,
    degreeElevenNormalTwoShallowBlock22,
    degreeElevenNormalTwoShallowBlock23,
    degreeElevenNormalTwoShallowBlock24,
    degreeElevenNormalTwoShallowBlock25,
    degreeElevenNormalTwoShallowBlock26,
    degreeElevenNormalTwoShallowBlock27,
    degreeElevenNormalTwoShallowBlock28,
    degreeElevenNormalTwoShallowBlock29,
    degreeElevenNormalTwoShallowBlock30,
    degreeElevenNormalTwoShallowBlock31,
    degreeElevenNormalTwoShallowBlock32,
    degreeElevenNormalTwoShallowBlock33,
    degreeElevenNormalTwoShallowBlock34,
    degreeElevenNormalTwoShallowBlock35,
    degreeElevenNormalTwoShallowBlock36,
    degreeElevenNormalTwoShallowBlock37,
    degreeElevenNormalTwoShallowBlock38,
    degreeElevenNormalTwoShallowBlock39,
    degreeElevenNormalTwoShallowBlock40
  ]

theorem degreeEleven_normalTwo_shallowBlocks_cover :
    (List.ofFn degreeElevenNormalTwoShallowBlocks).flatten =
      compatibleInvolutions normalElevenTwo := by
  apply permLists_eq_of_explicitSameB
  decide +kernel

end

end Submission.Section7LowIndexSearch
