module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexExplicitFrontier

@[expose] public section

/-! Branchwise shallow materialization of the normalElevenThree candidates. -/

namespace Submission.Section7LowIndexSearch

open Submission.Section7InvolutionMatching
open Submission.Section7LowIndexModels

noncomputable section

def degreeElevenThreeShallowPerm
    (values : Fin 11 → Fin 11)
    (hinvolution : ∀ i, values (values i) = i) :
    Equiv.Perm (Fin 11) where
  toFun := values
  invFun := values
  left_inv := hinvolution
  right_inv := hinvolution

def degreeElevenThreeShallowBlock00 : List (Equiv.Perm (Fin 11)) :=
  [
    degreeElevenThreeShallowPerm ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] (by decide),
    degreeElevenThreeShallowPerm ![0, 1, 2, 3, 4, 5, 7, 6, 9, 8, 10] (by decide),
    degreeElevenThreeShallowPerm ![0, 1, 2, 3, 4, 5, 7, 6, 10, 9, 8] (by decide),
    degreeElevenThreeShallowPerm ![0, 1, 2, 3, 4, 5, 8, 9, 6, 7, 10] (by decide),
    degreeElevenThreeShallowPerm ![0, 1, 2, 3, 4, 5, 8, 10, 6, 9, 7] (by decide),
    degreeElevenThreeShallowPerm ![0, 1, 2, 3, 4, 5, 9, 8, 7, 6, 10] (by decide),
    degreeElevenThreeShallowPerm ![0, 1, 2, 3, 4, 5, 10, 8, 7, 9, 6] (by decide),
    degreeElevenThreeShallowPerm ![0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 10] (by decide)
  ]

def degreeElevenThreeShallowBlock01 : List (Equiv.Perm (Fin 11)) :=
  [
    degreeElevenThreeShallowPerm ![0, 1, 2, 3, 7, 8, 6, 4, 5, 9, 10] (by decide),
    degreeElevenThreeShallowPerm ![0, 1, 2, 3, 8, 6, 5, 7, 4, 9, 10] (by decide),
    degreeElevenThreeShallowPerm ![0, 1, 2, 4, 3, 9, 6, 7, 8, 5, 10] (by decide),
    degreeElevenThreeShallowPerm ![0, 1, 2, 4, 3, 9, 7, 6, 10, 5, 8] (by decide),
    degreeElevenThreeShallowPerm ![0, 1, 2, 4, 3, 9, 8, 10, 6, 5, 7] (by decide),
    degreeElevenThreeShallowPerm ![0, 1, 2, 4, 3, 9, 10, 8, 7, 5, 6] (by decide),
    degreeElevenThreeShallowPerm ![0, 1, 2, 4, 3, 10, 6, 7, 8, 9, 5] (by decide),
    degreeElevenThreeShallowPerm ![0, 1, 2, 4, 3, 10, 7, 6, 9, 8, 5] (by decide)
  ]

def degreeElevenThreeShallowBlock02 : List (Equiv.Perm (Fin 11)) :=
  [
    degreeElevenThreeShallowPerm ![0, 1, 2, 4, 3, 10, 8, 9, 6, 7, 5] (by decide),
    degreeElevenThreeShallowPerm ![0, 1, 2, 4, 3, 10, 9, 8, 7, 6, 5] (by decide),
    degreeElevenThreeShallowPerm ![0, 1, 2, 5, 9, 3, 6, 7, 8, 4, 10] (by decide),
    degreeElevenThreeShallowPerm ![0, 1, 2, 5, 9, 3, 7, 6, 10, 4, 8] (by decide),
    degreeElevenThreeShallowPerm ![0, 1, 2, 5, 9, 3, 8, 10, 6, 4, 7] (by decide),
    degreeElevenThreeShallowPerm ![0, 1, 2, 5, 9, 3, 10, 8, 7, 4, 6] (by decide),
    degreeElevenThreeShallowPerm ![0, 1, 2, 5, 10, 3, 6, 7, 8, 9, 4] (by decide),
    degreeElevenThreeShallowPerm ![0, 1, 2, 5, 10, 3, 7, 6, 9, 8, 4] (by decide)
  ]

def degreeElevenThreeShallowBlock03 : List (Equiv.Perm (Fin 11)) :=
  [
    degreeElevenThreeShallowPerm ![0, 1, 2, 5, 10, 3, 8, 9, 6, 7, 4] (by decide),
    degreeElevenThreeShallowPerm ![0, 1, 2, 5, 10, 3, 9, 8, 7, 6, 4] (by decide),
    degreeElevenThreeShallowPerm ![0, 1, 2, 6, 4, 8, 3, 7, 5, 9, 10] (by decide),
    degreeElevenThreeShallowPerm ![0, 1, 2, 6, 7, 5, 3, 4, 8, 9, 10] (by decide),
    degreeElevenThreeShallowPerm ![0, 1, 2, 7, 4, 6, 5, 3, 8, 9, 10] (by decide),
    degreeElevenThreeShallowPerm ![0, 1, 2, 7, 8, 5, 6, 3, 4, 9, 10] (by decide),
    degreeElevenThreeShallowPerm ![0, 1, 2, 8, 4, 7, 6, 5, 3, 9, 10] (by decide),
    degreeElevenThreeShallowPerm ![0, 1, 2, 8, 6, 5, 4, 7, 3, 9, 10] (by decide)
  ]

def degreeElevenThreeShallowBlock04 : List (Equiv.Perm (Fin 11)) :=
  [
    degreeElevenThreeShallowPerm ![0, 1, 2, 9, 5, 4, 6, 7, 8, 3, 10] (by decide),
    degreeElevenThreeShallowPerm ![0, 1, 2, 9, 5, 4, 7, 6, 10, 3, 8] (by decide),
    degreeElevenThreeShallowPerm ![0, 1, 2, 9, 5, 4, 8, 10, 6, 3, 7] (by decide),
    degreeElevenThreeShallowPerm ![0, 1, 2, 9, 5, 4, 10, 8, 7, 3, 6] (by decide),
    degreeElevenThreeShallowPerm ![0, 1, 2, 10, 5, 4, 6, 7, 8, 9, 3] (by decide),
    degreeElevenThreeShallowPerm ![0, 1, 2, 10, 5, 4, 7, 6, 9, 8, 3] (by decide),
    degreeElevenThreeShallowPerm ![0, 1, 2, 10, 5, 4, 8, 9, 6, 7, 3] (by decide),
    degreeElevenThreeShallowPerm ![0, 1, 2, 10, 5, 4, 9, 8, 7, 6, 3] (by decide)
  ]

def degreeElevenThreeShallowBlock05 : List (Equiv.Perm (Fin 11)) :=
  [
    degreeElevenThreeShallowPerm ![0, 3, 4, 1, 2, 5, 6, 7, 8, 9, 10] (by decide),
    degreeElevenThreeShallowPerm ![0, 3, 4, 1, 2, 5, 7, 6, 9, 8, 10] (by decide),
    degreeElevenThreeShallowPerm ![0, 3, 4, 1, 2, 5, 7, 6, 10, 9, 8] (by decide),
    degreeElevenThreeShallowPerm ![0, 3, 4, 1, 2, 5, 8, 9, 6, 7, 10] (by decide),
    degreeElevenThreeShallowPerm ![0, 3, 4, 1, 2, 5, 8, 10, 6, 9, 7] (by decide),
    degreeElevenThreeShallowPerm ![0, 3, 4, 1, 2, 5, 9, 8, 7, 6, 10] (by decide),
    degreeElevenThreeShallowPerm ![0, 3, 4, 1, 2, 5, 10, 8, 7, 9, 6] (by decide)
  ]

def degreeElevenThreeShallowBlock06 : List (Equiv.Perm (Fin 11)) :=
  [
    degreeElevenThreeShallowPerm ![0, 4, 5, 3, 1, 2, 6, 7, 8, 9, 10] (by decide),
    degreeElevenThreeShallowPerm ![0, 4, 5, 3, 1, 2, 7, 6, 9, 8, 10] (by decide),
    degreeElevenThreeShallowPerm ![0, 4, 5, 3, 1, 2, 7, 6, 10, 9, 8] (by decide),
    degreeElevenThreeShallowPerm ![0, 4, 5, 3, 1, 2, 8, 9, 6, 7, 10] (by decide),
    degreeElevenThreeShallowPerm ![0, 4, 5, 3, 1, 2, 8, 10, 6, 9, 7] (by decide),
    degreeElevenThreeShallowPerm ![0, 4, 5, 3, 1, 2, 9, 8, 7, 6, 10] (by decide),
    degreeElevenThreeShallowPerm ![0, 4, 5, 3, 1, 2, 10, 8, 7, 9, 6] (by decide)
  ]

def degreeElevenThreeShallowBlock07 : List (Equiv.Perm (Fin 11)) :=
  [
    degreeElevenThreeShallowPerm ![0, 5, 3, 2, 4, 1, 6, 7, 8, 9, 10] (by decide),
    degreeElevenThreeShallowPerm ![0, 5, 3, 2, 4, 1, 7, 6, 9, 8, 10] (by decide),
    degreeElevenThreeShallowPerm ![0, 5, 3, 2, 4, 1, 7, 6, 10, 9, 8] (by decide),
    degreeElevenThreeShallowPerm ![0, 5, 3, 2, 4, 1, 8, 9, 6, 7, 10] (by decide),
    degreeElevenThreeShallowPerm ![0, 5, 3, 2, 4, 1, 8, 10, 6, 9, 7] (by decide),
    degreeElevenThreeShallowPerm ![0, 5, 3, 2, 4, 1, 9, 8, 7, 6, 10] (by decide),
    degreeElevenThreeShallowPerm ![0, 5, 3, 2, 4, 1, 10, 8, 7, 9, 6] (by decide)
  ]

def degreeElevenThreeShallowBlock08 : List (Equiv.Perm (Fin 11)) :=
  [
    degreeElevenThreeShallowPerm ![0, 6, 7, 3, 4, 5, 1, 2, 8, 9, 10] (by decide),
    degreeElevenThreeShallowPerm ![0, 6, 7, 4, 3, 9, 1, 2, 8, 5, 10] (by decide),
    degreeElevenThreeShallowPerm ![0, 6, 7, 4, 3, 10, 1, 2, 8, 9, 5] (by decide),
    degreeElevenThreeShallowPerm ![0, 6, 7, 5, 9, 3, 1, 2, 8, 4, 10] (by decide),
    degreeElevenThreeShallowPerm ![0, 6, 7, 5, 10, 3, 1, 2, 8, 9, 4] (by decide),
    degreeElevenThreeShallowPerm ![0, 6, 7, 9, 5, 4, 1, 2, 8, 3, 10] (by decide),
    degreeElevenThreeShallowPerm ![0, 6, 7, 10, 5, 4, 1, 2, 8, 9, 3] (by decide)
  ]

def degreeElevenThreeShallowBlock09 : List (Equiv.Perm (Fin 11)) :=
  [
    degreeElevenThreeShallowPerm ![0, 7, 8, 3, 4, 5, 6, 1, 2, 9, 10] (by decide),
    degreeElevenThreeShallowPerm ![0, 7, 8, 4, 3, 9, 6, 1, 2, 5, 10] (by decide),
    degreeElevenThreeShallowPerm ![0, 7, 8, 4, 3, 10, 6, 1, 2, 9, 5] (by decide),
    degreeElevenThreeShallowPerm ![0, 7, 8, 5, 9, 3, 6, 1, 2, 4, 10] (by decide),
    degreeElevenThreeShallowPerm ![0, 7, 8, 5, 10, 3, 6, 1, 2, 9, 4] (by decide),
    degreeElevenThreeShallowPerm ![0, 7, 8, 9, 5, 4, 6, 1, 2, 3, 10] (by decide),
    degreeElevenThreeShallowPerm ![0, 7, 8, 10, 5, 4, 6, 1, 2, 9, 3] (by decide)
  ]

def degreeElevenThreeShallowBlock10 : List (Equiv.Perm (Fin 11)) :=
  [
    degreeElevenThreeShallowPerm ![0, 8, 6, 3, 4, 5, 2, 7, 1, 9, 10] (by decide),
    degreeElevenThreeShallowPerm ![0, 8, 6, 4, 3, 9, 2, 7, 1, 5, 10] (by decide),
    degreeElevenThreeShallowPerm ![0, 8, 6, 4, 3, 10, 2, 7, 1, 9, 5] (by decide),
    degreeElevenThreeShallowPerm ![0, 8, 6, 5, 9, 3, 2, 7, 1, 4, 10] (by decide),
    degreeElevenThreeShallowPerm ![0, 8, 6, 5, 10, 3, 2, 7, 1, 9, 4] (by decide),
    degreeElevenThreeShallowPerm ![0, 8, 6, 9, 5, 4, 2, 7, 1, 3, 10] (by decide),
    degreeElevenThreeShallowPerm ![0, 8, 6, 10, 5, 4, 2, 7, 1, 9, 3] (by decide)
  ]

def degreeElevenThreeShallowBlock11 : List (Equiv.Perm (Fin 11)) :=
  [
    degreeElevenThreeShallowPerm ![1, 0, 9, 3, 4, 5, 6, 7, 8, 2, 10] (by decide),
    degreeElevenThreeShallowPerm ![1, 0, 9, 3, 4, 5, 7, 6, 10, 2, 8] (by decide),
    degreeElevenThreeShallowPerm ![1, 0, 9, 3, 4, 5, 8, 10, 6, 2, 7] (by decide),
    degreeElevenThreeShallowPerm ![1, 0, 9, 3, 4, 5, 10, 8, 7, 2, 6] (by decide),
    degreeElevenThreeShallowPerm ![1, 0, 9, 3, 6, 7, 4, 5, 8, 2, 10] (by decide),
    degreeElevenThreeShallowPerm ![1, 0, 9, 3, 7, 8, 6, 4, 5, 2, 10] (by decide),
    degreeElevenThreeShallowPerm ![1, 0, 9, 3, 8, 6, 5, 7, 4, 2, 10] (by decide),
    degreeElevenThreeShallowPerm ![1, 0, 9, 4, 3, 10, 6, 7, 8, 2, 5] (by decide)
  ]

def degreeElevenThreeShallowBlock12 : List (Equiv.Perm (Fin 11)) :=
  [
    degreeElevenThreeShallowPerm ![1, 0, 9, 5, 10, 3, 6, 7, 8, 2, 4] (by decide),
    degreeElevenThreeShallowPerm ![1, 0, 9, 6, 4, 8, 3, 7, 5, 2, 10] (by decide),
    degreeElevenThreeShallowPerm ![1, 0, 9, 6, 7, 5, 3, 4, 8, 2, 10] (by decide),
    degreeElevenThreeShallowPerm ![1, 0, 9, 7, 4, 6, 5, 3, 8, 2, 10] (by decide),
    degreeElevenThreeShallowPerm ![1, 0, 9, 7, 8, 5, 6, 3, 4, 2, 10] (by decide),
    degreeElevenThreeShallowPerm ![1, 0, 9, 8, 4, 7, 6, 5, 3, 2, 10] (by decide),
    degreeElevenThreeShallowPerm ![1, 0, 9, 8, 6, 5, 4, 7, 3, 2, 10] (by decide),
    degreeElevenThreeShallowPerm ![1, 0, 9, 10, 5, 4, 6, 7, 8, 2, 3] (by decide)
  ]

def degreeElevenThreeShallowBlock13 : List (Equiv.Perm (Fin 11)) :=
  [
    degreeElevenThreeShallowPerm ![1, 0, 10, 3, 4, 5, 6, 7, 8, 9, 2] (by decide),
    degreeElevenThreeShallowPerm ![1, 0, 10, 3, 4, 5, 7, 6, 9, 8, 2] (by decide),
    degreeElevenThreeShallowPerm ![1, 0, 10, 3, 4, 5, 8, 9, 6, 7, 2] (by decide),
    degreeElevenThreeShallowPerm ![1, 0, 10, 3, 4, 5, 9, 8, 7, 6, 2] (by decide),
    degreeElevenThreeShallowPerm ![1, 0, 10, 3, 6, 7, 4, 5, 8, 9, 2] (by decide),
    degreeElevenThreeShallowPerm ![1, 0, 10, 3, 7, 8, 6, 4, 5, 9, 2] (by decide),
    degreeElevenThreeShallowPerm ![1, 0, 10, 3, 8, 6, 5, 7, 4, 9, 2] (by decide),
    degreeElevenThreeShallowPerm ![1, 0, 10, 4, 3, 9, 6, 7, 8, 5, 2] (by decide)
  ]

def degreeElevenThreeShallowBlock14 : List (Equiv.Perm (Fin 11)) :=
  [
    degreeElevenThreeShallowPerm ![1, 0, 10, 5, 9, 3, 6, 7, 8, 4, 2] (by decide),
    degreeElevenThreeShallowPerm ![1, 0, 10, 6, 4, 8, 3, 7, 5, 9, 2] (by decide),
    degreeElevenThreeShallowPerm ![1, 0, 10, 6, 7, 5, 3, 4, 8, 9, 2] (by decide),
    degreeElevenThreeShallowPerm ![1, 0, 10, 7, 4, 6, 5, 3, 8, 9, 2] (by decide),
    degreeElevenThreeShallowPerm ![1, 0, 10, 7, 8, 5, 6, 3, 4, 9, 2] (by decide),
    degreeElevenThreeShallowPerm ![1, 0, 10, 8, 4, 7, 6, 5, 3, 9, 2] (by decide),
    degreeElevenThreeShallowPerm ![1, 0, 10, 8, 6, 5, 4, 7, 3, 9, 2] (by decide),
    degreeElevenThreeShallowPerm ![1, 0, 10, 9, 5, 4, 6, 7, 8, 3, 2] (by decide)
  ]

def degreeElevenThreeShallowBlock15 : List (Equiv.Perm (Fin 11)) :=
  [
    degreeElevenThreeShallowPerm ![2, 9, 0, 3, 4, 5, 6, 7, 8, 1, 10] (by decide),
    degreeElevenThreeShallowPerm ![2, 9, 0, 3, 4, 5, 7, 6, 10, 1, 8] (by decide),
    degreeElevenThreeShallowPerm ![2, 9, 0, 3, 4, 5, 8, 10, 6, 1, 7] (by decide),
    degreeElevenThreeShallowPerm ![2, 9, 0, 3, 4, 5, 10, 8, 7, 1, 6] (by decide),
    degreeElevenThreeShallowPerm ![2, 9, 0, 3, 6, 7, 4, 5, 8, 1, 10] (by decide),
    degreeElevenThreeShallowPerm ![2, 9, 0, 3, 7, 8, 6, 4, 5, 1, 10] (by decide),
    degreeElevenThreeShallowPerm ![2, 9, 0, 3, 8, 6, 5, 7, 4, 1, 10] (by decide),
    degreeElevenThreeShallowPerm ![2, 9, 0, 4, 3, 10, 6, 7, 8, 1, 5] (by decide)
  ]

def degreeElevenThreeShallowBlock16 : List (Equiv.Perm (Fin 11)) :=
  [
    degreeElevenThreeShallowPerm ![2, 9, 0, 5, 10, 3, 6, 7, 8, 1, 4] (by decide),
    degreeElevenThreeShallowPerm ![2, 9, 0, 6, 4, 8, 3, 7, 5, 1, 10] (by decide),
    degreeElevenThreeShallowPerm ![2, 9, 0, 6, 7, 5, 3, 4, 8, 1, 10] (by decide),
    degreeElevenThreeShallowPerm ![2, 9, 0, 7, 4, 6, 5, 3, 8, 1, 10] (by decide),
    degreeElevenThreeShallowPerm ![2, 9, 0, 7, 8, 5, 6, 3, 4, 1, 10] (by decide),
    degreeElevenThreeShallowPerm ![2, 9, 0, 8, 4, 7, 6, 5, 3, 1, 10] (by decide),
    degreeElevenThreeShallowPerm ![2, 9, 0, 8, 6, 5, 4, 7, 3, 1, 10] (by decide),
    degreeElevenThreeShallowPerm ![2, 9, 0, 10, 5, 4, 6, 7, 8, 1, 3] (by decide)
  ]

def degreeElevenThreeShallowBlock17 : List (Equiv.Perm (Fin 11)) :=
  [
    degreeElevenThreeShallowPerm ![2, 10, 0, 3, 4, 5, 6, 7, 8, 9, 1] (by decide),
    degreeElevenThreeShallowPerm ![2, 10, 0, 3, 4, 5, 7, 6, 9, 8, 1] (by decide),
    degreeElevenThreeShallowPerm ![2, 10, 0, 3, 4, 5, 8, 9, 6, 7, 1] (by decide),
    degreeElevenThreeShallowPerm ![2, 10, 0, 3, 4, 5, 9, 8, 7, 6, 1] (by decide),
    degreeElevenThreeShallowPerm ![2, 10, 0, 3, 6, 7, 4, 5, 8, 9, 1] (by decide),
    degreeElevenThreeShallowPerm ![2, 10, 0, 3, 7, 8, 6, 4, 5, 9, 1] (by decide),
    degreeElevenThreeShallowPerm ![2, 10, 0, 3, 8, 6, 5, 7, 4, 9, 1] (by decide),
    degreeElevenThreeShallowPerm ![2, 10, 0, 4, 3, 9, 6, 7, 8, 5, 1] (by decide)
  ]

def degreeElevenThreeShallowBlock18 : List (Equiv.Perm (Fin 11)) :=
  [
    degreeElevenThreeShallowPerm ![2, 10, 0, 5, 9, 3, 6, 7, 8, 4, 1] (by decide),
    degreeElevenThreeShallowPerm ![2, 10, 0, 6, 4, 8, 3, 7, 5, 9, 1] (by decide),
    degreeElevenThreeShallowPerm ![2, 10, 0, 6, 7, 5, 3, 4, 8, 9, 1] (by decide),
    degreeElevenThreeShallowPerm ![2, 10, 0, 7, 4, 6, 5, 3, 8, 9, 1] (by decide),
    degreeElevenThreeShallowPerm ![2, 10, 0, 7, 8, 5, 6, 3, 4, 9, 1] (by decide),
    degreeElevenThreeShallowPerm ![2, 10, 0, 8, 4, 7, 6, 5, 3, 9, 1] (by decide),
    degreeElevenThreeShallowPerm ![2, 10, 0, 8, 6, 5, 4, 7, 3, 9, 1] (by decide),
    degreeElevenThreeShallowPerm ![2, 10, 0, 9, 5, 4, 6, 7, 8, 3, 1] (by decide)
  ]

def degreeElevenThreeShallowBlock19 : List (Equiv.Perm (Fin 11)) :=
  [
    degreeElevenThreeShallowPerm ![3, 1, 5, 0, 4, 2, 6, 7, 8, 9, 10] (by decide),
    degreeElevenThreeShallowPerm ![3, 1, 5, 0, 4, 2, 7, 6, 9, 8, 10] (by decide),
    degreeElevenThreeShallowPerm ![3, 1, 5, 0, 4, 2, 7, 6, 10, 9, 8] (by decide),
    degreeElevenThreeShallowPerm ![3, 1, 5, 0, 4, 2, 8, 9, 6, 7, 10] (by decide),
    degreeElevenThreeShallowPerm ![3, 1, 5, 0, 4, 2, 8, 10, 6, 9, 7] (by decide),
    degreeElevenThreeShallowPerm ![3, 1, 5, 0, 4, 2, 9, 8, 7, 6, 10] (by decide),
    degreeElevenThreeShallowPerm ![3, 1, 5, 0, 4, 2, 10, 8, 7, 9, 6] (by decide)
  ]

def degreeElevenThreeShallowBlock20 : List (Equiv.Perm (Fin 11)) :=
  [
    degreeElevenThreeShallowPerm ![3, 4, 2, 0, 1, 5, 6, 7, 8, 9, 10] (by decide),
    degreeElevenThreeShallowPerm ![3, 4, 2, 0, 1, 5, 7, 6, 9, 8, 10] (by decide),
    degreeElevenThreeShallowPerm ![3, 4, 2, 0, 1, 5, 7, 6, 10, 9, 8] (by decide),
    degreeElevenThreeShallowPerm ![3, 4, 2, 0, 1, 5, 8, 9, 6, 7, 10] (by decide),
    degreeElevenThreeShallowPerm ![3, 4, 2, 0, 1, 5, 8, 10, 6, 9, 7] (by decide),
    degreeElevenThreeShallowPerm ![3, 4, 2, 0, 1, 5, 9, 8, 7, 6, 10] (by decide),
    degreeElevenThreeShallowPerm ![3, 4, 2, 0, 1, 5, 10, 8, 7, 9, 6] (by decide)
  ]

def degreeElevenThreeShallowBlock21 : List (Equiv.Perm (Fin 11)) :=
  [
    degreeElevenThreeShallowPerm ![4, 1, 3, 2, 0, 5, 6, 7, 8, 9, 10] (by decide),
    degreeElevenThreeShallowPerm ![4, 1, 3, 2, 0, 5, 7, 6, 9, 8, 10] (by decide),
    degreeElevenThreeShallowPerm ![4, 1, 3, 2, 0, 5, 7, 6, 10, 9, 8] (by decide),
    degreeElevenThreeShallowPerm ![4, 1, 3, 2, 0, 5, 8, 9, 6, 7, 10] (by decide),
    degreeElevenThreeShallowPerm ![4, 1, 3, 2, 0, 5, 8, 10, 6, 9, 7] (by decide),
    degreeElevenThreeShallowPerm ![4, 1, 3, 2, 0, 5, 9, 8, 7, 6, 10] (by decide),
    degreeElevenThreeShallowPerm ![4, 1, 3, 2, 0, 5, 10, 8, 7, 9, 6] (by decide)
  ]

def degreeElevenThreeShallowBlock22 : List (Equiv.Perm (Fin 11)) :=
  [
    degreeElevenThreeShallowPerm ![4, 5, 2, 3, 0, 1, 6, 7, 8, 9, 10] (by decide),
    degreeElevenThreeShallowPerm ![4, 5, 2, 3, 0, 1, 7, 6, 9, 8, 10] (by decide),
    degreeElevenThreeShallowPerm ![4, 5, 2, 3, 0, 1, 7, 6, 10, 9, 8] (by decide),
    degreeElevenThreeShallowPerm ![4, 5, 2, 3, 0, 1, 8, 9, 6, 7, 10] (by decide),
    degreeElevenThreeShallowPerm ![4, 5, 2, 3, 0, 1, 8, 10, 6, 9, 7] (by decide),
    degreeElevenThreeShallowPerm ![4, 5, 2, 3, 0, 1, 9, 8, 7, 6, 10] (by decide),
    degreeElevenThreeShallowPerm ![4, 5, 2, 3, 0, 1, 10, 8, 7, 9, 6] (by decide)
  ]

def degreeElevenThreeShallowBlock23 : List (Equiv.Perm (Fin 11)) :=
  [
    degreeElevenThreeShallowPerm ![5, 1, 4, 3, 2, 0, 6, 7, 8, 9, 10] (by decide),
    degreeElevenThreeShallowPerm ![5, 1, 4, 3, 2, 0, 7, 6, 9, 8, 10] (by decide),
    degreeElevenThreeShallowPerm ![5, 1, 4, 3, 2, 0, 7, 6, 10, 9, 8] (by decide),
    degreeElevenThreeShallowPerm ![5, 1, 4, 3, 2, 0, 8, 9, 6, 7, 10] (by decide),
    degreeElevenThreeShallowPerm ![5, 1, 4, 3, 2, 0, 8, 10, 6, 9, 7] (by decide),
    degreeElevenThreeShallowPerm ![5, 1, 4, 3, 2, 0, 9, 8, 7, 6, 10] (by decide),
    degreeElevenThreeShallowPerm ![5, 1, 4, 3, 2, 0, 10, 8, 7, 9, 6] (by decide)
  ]

def degreeElevenThreeShallowBlock24 : List (Equiv.Perm (Fin 11)) :=
  [
    degreeElevenThreeShallowPerm ![5, 3, 2, 1, 4, 0, 6, 7, 8, 9, 10] (by decide),
    degreeElevenThreeShallowPerm ![5, 3, 2, 1, 4, 0, 7, 6, 9, 8, 10] (by decide),
    degreeElevenThreeShallowPerm ![5, 3, 2, 1, 4, 0, 7, 6, 10, 9, 8] (by decide),
    degreeElevenThreeShallowPerm ![5, 3, 2, 1, 4, 0, 8, 9, 6, 7, 10] (by decide),
    degreeElevenThreeShallowPerm ![5, 3, 2, 1, 4, 0, 8, 10, 6, 9, 7] (by decide),
    degreeElevenThreeShallowPerm ![5, 3, 2, 1, 4, 0, 9, 8, 7, 6, 10] (by decide),
    degreeElevenThreeShallowPerm ![5, 3, 2, 1, 4, 0, 10, 8, 7, 9, 6] (by decide)
  ]

def degreeElevenThreeShallowBlock25 : List (Equiv.Perm (Fin 11)) :=
  [
    degreeElevenThreeShallowPerm ![6, 1, 8, 3, 4, 5, 0, 7, 2, 9, 10] (by decide),
    degreeElevenThreeShallowPerm ![6, 1, 8, 4, 3, 9, 0, 7, 2, 5, 10] (by decide),
    degreeElevenThreeShallowPerm ![6, 1, 8, 4, 3, 10, 0, 7, 2, 9, 5] (by decide),
    degreeElevenThreeShallowPerm ![6, 1, 8, 5, 9, 3, 0, 7, 2, 4, 10] (by decide),
    degreeElevenThreeShallowPerm ![6, 1, 8, 5, 10, 3, 0, 7, 2, 9, 4] (by decide),
    degreeElevenThreeShallowPerm ![6, 1, 8, 9, 5, 4, 0, 7, 2, 3, 10] (by decide),
    degreeElevenThreeShallowPerm ![6, 1, 8, 10, 5, 4, 0, 7, 2, 9, 3] (by decide)
  ]

def degreeElevenThreeShallowBlock26 : List (Equiv.Perm (Fin 11)) :=
  [
    degreeElevenThreeShallowPerm ![6, 7, 2, 3, 4, 5, 0, 1, 8, 9, 10] (by decide),
    degreeElevenThreeShallowPerm ![6, 7, 2, 4, 3, 9, 0, 1, 8, 5, 10] (by decide),
    degreeElevenThreeShallowPerm ![6, 7, 2, 4, 3, 10, 0, 1, 8, 9, 5] (by decide),
    degreeElevenThreeShallowPerm ![6, 7, 2, 5, 9, 3, 0, 1, 8, 4, 10] (by decide),
    degreeElevenThreeShallowPerm ![6, 7, 2, 5, 10, 3, 0, 1, 8, 9, 4] (by decide),
    degreeElevenThreeShallowPerm ![6, 7, 2, 9, 5, 4, 0, 1, 8, 3, 10] (by decide),
    degreeElevenThreeShallowPerm ![6, 7, 2, 10, 5, 4, 0, 1, 8, 9, 3] (by decide)
  ]

def degreeElevenThreeShallowBlock27 : List (Equiv.Perm (Fin 11)) :=
  [
    degreeElevenThreeShallowPerm ![7, 1, 6, 3, 4, 5, 2, 0, 8, 9, 10] (by decide),
    degreeElevenThreeShallowPerm ![7, 1, 6, 4, 3, 9, 2, 0, 8, 5, 10] (by decide),
    degreeElevenThreeShallowPerm ![7, 1, 6, 4, 3, 10, 2, 0, 8, 9, 5] (by decide),
    degreeElevenThreeShallowPerm ![7, 1, 6, 5, 9, 3, 2, 0, 8, 4, 10] (by decide),
    degreeElevenThreeShallowPerm ![7, 1, 6, 5, 10, 3, 2, 0, 8, 9, 4] (by decide),
    degreeElevenThreeShallowPerm ![7, 1, 6, 9, 5, 4, 2, 0, 8, 3, 10] (by decide),
    degreeElevenThreeShallowPerm ![7, 1, 6, 10, 5, 4, 2, 0, 8, 9, 3] (by decide)
  ]

def degreeElevenThreeShallowBlock28 : List (Equiv.Perm (Fin 11)) :=
  [
    degreeElevenThreeShallowPerm ![7, 8, 2, 3, 4, 5, 6, 0, 1, 9, 10] (by decide),
    degreeElevenThreeShallowPerm ![7, 8, 2, 4, 3, 9, 6, 0, 1, 5, 10] (by decide),
    degreeElevenThreeShallowPerm ![7, 8, 2, 4, 3, 10, 6, 0, 1, 9, 5] (by decide),
    degreeElevenThreeShallowPerm ![7, 8, 2, 5, 9, 3, 6, 0, 1, 4, 10] (by decide),
    degreeElevenThreeShallowPerm ![7, 8, 2, 5, 10, 3, 6, 0, 1, 9, 4] (by decide),
    degreeElevenThreeShallowPerm ![7, 8, 2, 9, 5, 4, 6, 0, 1, 3, 10] (by decide),
    degreeElevenThreeShallowPerm ![7, 8, 2, 10, 5, 4, 6, 0, 1, 9, 3] (by decide)
  ]

def degreeElevenThreeShallowBlock29 : List (Equiv.Perm (Fin 11)) :=
  [
    degreeElevenThreeShallowPerm ![8, 1, 7, 3, 4, 5, 6, 2, 0, 9, 10] (by decide),
    degreeElevenThreeShallowPerm ![8, 1, 7, 4, 3, 9, 6, 2, 0, 5, 10] (by decide),
    degreeElevenThreeShallowPerm ![8, 1, 7, 4, 3, 10, 6, 2, 0, 9, 5] (by decide),
    degreeElevenThreeShallowPerm ![8, 1, 7, 5, 9, 3, 6, 2, 0, 4, 10] (by decide),
    degreeElevenThreeShallowPerm ![8, 1, 7, 5, 10, 3, 6, 2, 0, 9, 4] (by decide),
    degreeElevenThreeShallowPerm ![8, 1, 7, 9, 5, 4, 6, 2, 0, 3, 10] (by decide),
    degreeElevenThreeShallowPerm ![8, 1, 7, 10, 5, 4, 6, 2, 0, 9, 3] (by decide)
  ]

def degreeElevenThreeShallowBlock30 : List (Equiv.Perm (Fin 11)) :=
  [
    degreeElevenThreeShallowPerm ![8, 6, 2, 3, 4, 5, 1, 7, 0, 9, 10] (by decide),
    degreeElevenThreeShallowPerm ![8, 6, 2, 4, 3, 9, 1, 7, 0, 5, 10] (by decide),
    degreeElevenThreeShallowPerm ![8, 6, 2, 4, 3, 10, 1, 7, 0, 9, 5] (by decide),
    degreeElevenThreeShallowPerm ![8, 6, 2, 5, 9, 3, 1, 7, 0, 4, 10] (by decide),
    degreeElevenThreeShallowPerm ![8, 6, 2, 5, 10, 3, 1, 7, 0, 9, 4] (by decide),
    degreeElevenThreeShallowPerm ![8, 6, 2, 9, 5, 4, 1, 7, 0, 3, 10] (by decide),
    degreeElevenThreeShallowPerm ![8, 6, 2, 10, 5, 4, 1, 7, 0, 9, 3] (by decide)
  ]

def degreeElevenThreeShallowBlock31 : List (Equiv.Perm (Fin 11)) :=
  [
    degreeElevenThreeShallowPerm ![9, 2, 1, 3, 4, 5, 6, 7, 8, 0, 10] (by decide),
    degreeElevenThreeShallowPerm ![9, 2, 1, 3, 4, 5, 7, 6, 10, 0, 8] (by decide),
    degreeElevenThreeShallowPerm ![9, 2, 1, 3, 4, 5, 8, 10, 6, 0, 7] (by decide),
    degreeElevenThreeShallowPerm ![9, 2, 1, 3, 4, 5, 10, 8, 7, 0, 6] (by decide),
    degreeElevenThreeShallowPerm ![9, 2, 1, 3, 6, 7, 4, 5, 8, 0, 10] (by decide),
    degreeElevenThreeShallowPerm ![9, 2, 1, 3, 7, 8, 6, 4, 5, 0, 10] (by decide),
    degreeElevenThreeShallowPerm ![9, 2, 1, 3, 8, 6, 5, 7, 4, 0, 10] (by decide),
    degreeElevenThreeShallowPerm ![9, 2, 1, 4, 3, 10, 6, 7, 8, 0, 5] (by decide)
  ]

def degreeElevenThreeShallowBlock32 : List (Equiv.Perm (Fin 11)) :=
  [
    degreeElevenThreeShallowPerm ![9, 2, 1, 5, 10, 3, 6, 7, 8, 0, 4] (by decide),
    degreeElevenThreeShallowPerm ![9, 2, 1, 6, 4, 8, 3, 7, 5, 0, 10] (by decide),
    degreeElevenThreeShallowPerm ![9, 2, 1, 6, 7, 5, 3, 4, 8, 0, 10] (by decide),
    degreeElevenThreeShallowPerm ![9, 2, 1, 7, 4, 6, 5, 3, 8, 0, 10] (by decide),
    degreeElevenThreeShallowPerm ![9, 2, 1, 7, 8, 5, 6, 3, 4, 0, 10] (by decide),
    degreeElevenThreeShallowPerm ![9, 2, 1, 8, 4, 7, 6, 5, 3, 0, 10] (by decide),
    degreeElevenThreeShallowPerm ![9, 2, 1, 8, 6, 5, 4, 7, 3, 0, 10] (by decide),
    degreeElevenThreeShallowPerm ![9, 2, 1, 10, 5, 4, 6, 7, 8, 0, 3] (by decide)
  ]

def degreeElevenThreeShallowBlock33 : List (Equiv.Perm (Fin 11)) :=
  [
    degreeElevenThreeShallowPerm ![10, 2, 1, 3, 4, 5, 6, 7, 8, 9, 0] (by decide),
    degreeElevenThreeShallowPerm ![10, 2, 1, 3, 4, 5, 7, 6, 9, 8, 0] (by decide),
    degreeElevenThreeShallowPerm ![10, 2, 1, 3, 4, 5, 8, 9, 6, 7, 0] (by decide),
    degreeElevenThreeShallowPerm ![10, 2, 1, 3, 4, 5, 9, 8, 7, 6, 0] (by decide),
    degreeElevenThreeShallowPerm ![10, 2, 1, 3, 6, 7, 4, 5, 8, 9, 0] (by decide),
    degreeElevenThreeShallowPerm ![10, 2, 1, 3, 7, 8, 6, 4, 5, 9, 0] (by decide),
    degreeElevenThreeShallowPerm ![10, 2, 1, 3, 8, 6, 5, 7, 4, 9, 0] (by decide),
    degreeElevenThreeShallowPerm ![10, 2, 1, 4, 3, 9, 6, 7, 8, 5, 0] (by decide)
  ]

def degreeElevenThreeShallowBlock34 : List (Equiv.Perm (Fin 11)) :=
  [
    degreeElevenThreeShallowPerm ![10, 2, 1, 5, 9, 3, 6, 7, 8, 4, 0] (by decide),
    degreeElevenThreeShallowPerm ![10, 2, 1, 6, 4, 8, 3, 7, 5, 9, 0] (by decide),
    degreeElevenThreeShallowPerm ![10, 2, 1, 6, 7, 5, 3, 4, 8, 9, 0] (by decide),
    degreeElevenThreeShallowPerm ![10, 2, 1, 7, 4, 6, 5, 3, 8, 9, 0] (by decide),
    degreeElevenThreeShallowPerm ![10, 2, 1, 7, 8, 5, 6, 3, 4, 9, 0] (by decide),
    degreeElevenThreeShallowPerm ![10, 2, 1, 8, 4, 7, 6, 5, 3, 9, 0] (by decide),
    degreeElevenThreeShallowPerm ![10, 2, 1, 8, 6, 5, 4, 7, 3, 9, 0] (by decide),
    degreeElevenThreeShallowPerm ![10, 2, 1, 9, 5, 4, 6, 7, 8, 3, 0] (by decide)
  ]

def degreeElevenThreeShallowBlocks :
    Fin 35 → List (Equiv.Perm (Fin 11)) :=
  ![
    degreeElevenThreeShallowBlock00,
    degreeElevenThreeShallowBlock01,
    degreeElevenThreeShallowBlock02,
    degreeElevenThreeShallowBlock03,
    degreeElevenThreeShallowBlock04,
    degreeElevenThreeShallowBlock05,
    degreeElevenThreeShallowBlock06,
    degreeElevenThreeShallowBlock07,
    degreeElevenThreeShallowBlock08,
    degreeElevenThreeShallowBlock09,
    degreeElevenThreeShallowBlock10,
    degreeElevenThreeShallowBlock11,
    degreeElevenThreeShallowBlock12,
    degreeElevenThreeShallowBlock13,
    degreeElevenThreeShallowBlock14,
    degreeElevenThreeShallowBlock15,
    degreeElevenThreeShallowBlock16,
    degreeElevenThreeShallowBlock17,
    degreeElevenThreeShallowBlock18,
    degreeElevenThreeShallowBlock19,
    degreeElevenThreeShallowBlock20,
    degreeElevenThreeShallowBlock21,
    degreeElevenThreeShallowBlock22,
    degreeElevenThreeShallowBlock23,
    degreeElevenThreeShallowBlock24,
    degreeElevenThreeShallowBlock25,
    degreeElevenThreeShallowBlock26,
    degreeElevenThreeShallowBlock27,
    degreeElevenThreeShallowBlock28,
    degreeElevenThreeShallowBlock29,
    degreeElevenThreeShallowBlock30,
    degreeElevenThreeShallowBlock31,
    degreeElevenThreeShallowBlock32,
    degreeElevenThreeShallowBlock33,
    degreeElevenThreeShallowBlock34
  ]

theorem degreeEleven_normalThree_shallowBlocks_cover :
    (List.ofFn degreeElevenThreeShallowBlocks).flatten =
      compatibleInvolutions normalElevenThree := by
  apply permLists_eq_of_explicitSameB
  decide +kernel

end

end Submission.Section7LowIndexSearch
