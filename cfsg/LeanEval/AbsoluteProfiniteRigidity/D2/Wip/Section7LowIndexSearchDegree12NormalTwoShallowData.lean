module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexExplicitFrontier

@[expose] public section

/-! Branchwise shallow materialization of the normalTwelveTwo candidates. -/

namespace Submission.Section7LowIndexSearch

open Submission.Section7InvolutionMatching
open Submission.Section7LowIndexModels

noncomputable section

def degreeTwelveTwoShallowPerm
    (values : Fin 12 → Fin 12)
    (hinvolution : ∀ i, values (values i) = i) :
    Equiv.Perm (Fin 12) where
  toFun := values
  invFun := values
  left_inv := hinvolution
  right_inv := hinvolution

def degreeTwelveTwoShallowBlock00 : List (Equiv.Perm (Fin 12)) :=
  [
    degreeTwelveTwoShallowPerm ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11] (by decide),
    degreeTwelveTwoShallowPerm ![0, 1, 2, 4, 3, 6, 5, 7, 8, 9, 10, 11] (by decide),
    degreeTwelveTwoShallowPerm ![0, 1, 2, 4, 3, 7, 6, 5, 8, 9, 10, 11] (by decide),
    degreeTwelveTwoShallowPerm ![0, 1, 2, 4, 3, 8, 6, 7, 5, 9, 10, 11] (by decide),
    degreeTwelveTwoShallowPerm ![0, 1, 2, 4, 3, 9, 6, 7, 8, 5, 10, 11] (by decide),
    degreeTwelveTwoShallowPerm ![0, 1, 2, 4, 3, 10, 6, 7, 8, 9, 5, 11] (by decide),
    degreeTwelveTwoShallowPerm ![0, 1, 2, 4, 3, 11, 6, 7, 8, 9, 10, 5] (by decide),
    degreeTwelveTwoShallowPerm ![0, 1, 2, 5, 6, 3, 4, 7, 8, 9, 10, 11] (by decide)
  ]

def degreeTwelveTwoShallowBlock01 : List (Equiv.Perm (Fin 12)) :=
  [
    degreeTwelveTwoShallowPerm ![0, 1, 2, 5, 7, 3, 6, 4, 8, 9, 10, 11] (by decide),
    degreeTwelveTwoShallowPerm ![0, 1, 2, 5, 8, 3, 6, 7, 4, 9, 10, 11] (by decide),
    degreeTwelveTwoShallowPerm ![0, 1, 2, 5, 9, 3, 6, 7, 8, 4, 10, 11] (by decide),
    degreeTwelveTwoShallowPerm ![0, 1, 2, 5, 10, 3, 6, 7, 8, 9, 4, 11] (by decide),
    degreeTwelveTwoShallowPerm ![0, 1, 2, 5, 11, 3, 6, 7, 8, 9, 10, 4] (by decide),
    degreeTwelveTwoShallowPerm ![0, 1, 2, 6, 5, 4, 3, 7, 8, 9, 10, 11] (by decide),
    degreeTwelveTwoShallowPerm ![0, 1, 2, 7, 5, 4, 6, 3, 8, 9, 10, 11] (by decide),
    degreeTwelveTwoShallowPerm ![0, 1, 2, 8, 5, 4, 6, 7, 3, 9, 10, 11] (by decide)
  ]

def degreeTwelveTwoShallowBlock02 : List (Equiv.Perm (Fin 12)) :=
  [
    degreeTwelveTwoShallowPerm ![0, 1, 2, 9, 5, 4, 6, 7, 8, 3, 10, 11] (by decide),
    degreeTwelveTwoShallowPerm ![0, 1, 2, 10, 5, 4, 6, 7, 8, 9, 3, 11] (by decide),
    degreeTwelveTwoShallowPerm ![0, 1, 2, 11, 5, 4, 6, 7, 8, 9, 10, 3] (by decide)
  ]

def degreeTwelveTwoShallowBlock03 : List (Equiv.Perm (Fin 12)) :=
  [
    degreeTwelveTwoShallowPerm ![0, 3, 4, 1, 2, 5, 6, 7, 8, 9, 10, 11] (by decide)
  ]

def degreeTwelveTwoShallowBlock04 : List (Equiv.Perm (Fin 12)) :=
  [
    degreeTwelveTwoShallowPerm ![0, 4, 5, 3, 1, 2, 6, 7, 8, 9, 10, 11] (by decide)
  ]

def degreeTwelveTwoShallowBlock05 : List (Equiv.Perm (Fin 12)) :=
  [
    degreeTwelveTwoShallowPerm ![0, 5, 3, 2, 4, 1, 6, 7, 8, 9, 10, 11] (by decide)
  ]

def degreeTwelveTwoShallowBlock06 : List (Equiv.Perm (Fin 12)) :=
  [
    degreeTwelveTwoShallowPerm ![1, 0, 6, 3, 4, 5, 2, 7, 8, 9, 10, 11] (by decide),
    degreeTwelveTwoShallowPerm ![1, 0, 6, 4, 3, 7, 2, 5, 8, 9, 10, 11] (by decide),
    degreeTwelveTwoShallowPerm ![1, 0, 6, 4, 3, 8, 2, 7, 5, 9, 10, 11] (by decide),
    degreeTwelveTwoShallowPerm ![1, 0, 6, 4, 3, 9, 2, 7, 8, 5, 10, 11] (by decide),
    degreeTwelveTwoShallowPerm ![1, 0, 6, 4, 3, 10, 2, 7, 8, 9, 5, 11] (by decide),
    degreeTwelveTwoShallowPerm ![1, 0, 6, 4, 3, 11, 2, 7, 8, 9, 10, 5] (by decide),
    degreeTwelveTwoShallowPerm ![1, 0, 6, 5, 7, 3, 2, 4, 8, 9, 10, 11] (by decide),
    degreeTwelveTwoShallowPerm ![1, 0, 6, 5, 8, 3, 2, 7, 4, 9, 10, 11] (by decide)
  ]

def degreeTwelveTwoShallowBlock07 : List (Equiv.Perm (Fin 12)) :=
  [
    degreeTwelveTwoShallowPerm ![1, 0, 6, 5, 9, 3, 2, 7, 8, 4, 10, 11] (by decide),
    degreeTwelveTwoShallowPerm ![1, 0, 6, 5, 10, 3, 2, 7, 8, 9, 4, 11] (by decide),
    degreeTwelveTwoShallowPerm ![1, 0, 6, 5, 11, 3, 2, 7, 8, 9, 10, 4] (by decide),
    degreeTwelveTwoShallowPerm ![1, 0, 6, 7, 5, 4, 2, 3, 8, 9, 10, 11] (by decide),
    degreeTwelveTwoShallowPerm ![1, 0, 6, 8, 5, 4, 2, 7, 3, 9, 10, 11] (by decide),
    degreeTwelveTwoShallowPerm ![1, 0, 6, 9, 5, 4, 2, 7, 8, 3, 10, 11] (by decide),
    degreeTwelveTwoShallowPerm ![1, 0, 6, 10, 5, 4, 2, 7, 8, 9, 3, 11] (by decide),
    degreeTwelveTwoShallowPerm ![1, 0, 6, 11, 5, 4, 2, 7, 8, 9, 10, 3] (by decide)
  ]

def degreeTwelveTwoShallowBlock08 : List (Equiv.Perm (Fin 12)) :=
  [
    degreeTwelveTwoShallowPerm ![1, 0, 7, 3, 4, 5, 6, 2, 8, 9, 10, 11] (by decide),
    degreeTwelveTwoShallowPerm ![1, 0, 7, 4, 3, 6, 5, 2, 8, 9, 10, 11] (by decide),
    degreeTwelveTwoShallowPerm ![1, 0, 7, 4, 3, 8, 6, 2, 5, 9, 10, 11] (by decide),
    degreeTwelveTwoShallowPerm ![1, 0, 7, 4, 3, 9, 6, 2, 8, 5, 10, 11] (by decide),
    degreeTwelveTwoShallowPerm ![1, 0, 7, 4, 3, 10, 6, 2, 8, 9, 5, 11] (by decide),
    degreeTwelveTwoShallowPerm ![1, 0, 7, 4, 3, 11, 6, 2, 8, 9, 10, 5] (by decide),
    degreeTwelveTwoShallowPerm ![1, 0, 7, 5, 6, 3, 4, 2, 8, 9, 10, 11] (by decide),
    degreeTwelveTwoShallowPerm ![1, 0, 7, 5, 8, 3, 6, 2, 4, 9, 10, 11] (by decide)
  ]

def degreeTwelveTwoShallowBlock09 : List (Equiv.Perm (Fin 12)) :=
  [
    degreeTwelveTwoShallowPerm ![1, 0, 7, 5, 9, 3, 6, 2, 8, 4, 10, 11] (by decide),
    degreeTwelveTwoShallowPerm ![1, 0, 7, 5, 10, 3, 6, 2, 8, 9, 4, 11] (by decide),
    degreeTwelveTwoShallowPerm ![1, 0, 7, 5, 11, 3, 6, 2, 8, 9, 10, 4] (by decide),
    degreeTwelveTwoShallowPerm ![1, 0, 7, 6, 5, 4, 3, 2, 8, 9, 10, 11] (by decide),
    degreeTwelveTwoShallowPerm ![1, 0, 7, 8, 5, 4, 6, 2, 3, 9, 10, 11] (by decide),
    degreeTwelveTwoShallowPerm ![1, 0, 7, 9, 5, 4, 6, 2, 8, 3, 10, 11] (by decide),
    degreeTwelveTwoShallowPerm ![1, 0, 7, 10, 5, 4, 6, 2, 8, 9, 3, 11] (by decide),
    degreeTwelveTwoShallowPerm ![1, 0, 7, 11, 5, 4, 6, 2, 8, 9, 10, 3] (by decide)
  ]

def degreeTwelveTwoShallowBlock10 : List (Equiv.Perm (Fin 12)) :=
  [
    degreeTwelveTwoShallowPerm ![1, 0, 8, 3, 4, 5, 6, 7, 2, 9, 10, 11] (by decide),
    degreeTwelveTwoShallowPerm ![1, 0, 8, 4, 3, 6, 5, 7, 2, 9, 10, 11] (by decide),
    degreeTwelveTwoShallowPerm ![1, 0, 8, 4, 3, 7, 6, 5, 2, 9, 10, 11] (by decide),
    degreeTwelveTwoShallowPerm ![1, 0, 8, 4, 3, 9, 6, 7, 2, 5, 10, 11] (by decide),
    degreeTwelveTwoShallowPerm ![1, 0, 8, 4, 3, 10, 6, 7, 2, 9, 5, 11] (by decide),
    degreeTwelveTwoShallowPerm ![1, 0, 8, 4, 3, 11, 6, 7, 2, 9, 10, 5] (by decide),
    degreeTwelveTwoShallowPerm ![1, 0, 8, 5, 6, 3, 4, 7, 2, 9, 10, 11] (by decide),
    degreeTwelveTwoShallowPerm ![1, 0, 8, 5, 7, 3, 6, 4, 2, 9, 10, 11] (by decide)
  ]

def degreeTwelveTwoShallowBlock11 : List (Equiv.Perm (Fin 12)) :=
  [
    degreeTwelveTwoShallowPerm ![1, 0, 8, 5, 9, 3, 6, 7, 2, 4, 10, 11] (by decide),
    degreeTwelveTwoShallowPerm ![1, 0, 8, 5, 10, 3, 6, 7, 2, 9, 4, 11] (by decide),
    degreeTwelveTwoShallowPerm ![1, 0, 8, 5, 11, 3, 6, 7, 2, 9, 10, 4] (by decide),
    degreeTwelveTwoShallowPerm ![1, 0, 8, 6, 5, 4, 3, 7, 2, 9, 10, 11] (by decide),
    degreeTwelveTwoShallowPerm ![1, 0, 8, 7, 5, 4, 6, 3, 2, 9, 10, 11] (by decide),
    degreeTwelveTwoShallowPerm ![1, 0, 8, 9, 5, 4, 6, 7, 2, 3, 10, 11] (by decide),
    degreeTwelveTwoShallowPerm ![1, 0, 8, 10, 5, 4, 6, 7, 2, 9, 3, 11] (by decide),
    degreeTwelveTwoShallowPerm ![1, 0, 8, 11, 5, 4, 6, 7, 2, 9, 10, 3] (by decide)
  ]

def degreeTwelveTwoShallowBlock12 : List (Equiv.Perm (Fin 12)) :=
  [
    degreeTwelveTwoShallowPerm ![1, 0, 9, 3, 4, 5, 6, 7, 8, 2, 10, 11] (by decide),
    degreeTwelveTwoShallowPerm ![1, 0, 9, 4, 3, 6, 5, 7, 8, 2, 10, 11] (by decide),
    degreeTwelveTwoShallowPerm ![1, 0, 9, 4, 3, 7, 6, 5, 8, 2, 10, 11] (by decide),
    degreeTwelveTwoShallowPerm ![1, 0, 9, 4, 3, 8, 6, 7, 5, 2, 10, 11] (by decide),
    degreeTwelveTwoShallowPerm ![1, 0, 9, 4, 3, 10, 6, 7, 8, 2, 5, 11] (by decide),
    degreeTwelveTwoShallowPerm ![1, 0, 9, 4, 3, 11, 6, 7, 8, 2, 10, 5] (by decide),
    degreeTwelveTwoShallowPerm ![1, 0, 9, 5, 6, 3, 4, 7, 8, 2, 10, 11] (by decide),
    degreeTwelveTwoShallowPerm ![1, 0, 9, 5, 7, 3, 6, 4, 8, 2, 10, 11] (by decide)
  ]

def degreeTwelveTwoShallowBlock13 : List (Equiv.Perm (Fin 12)) :=
  [
    degreeTwelveTwoShallowPerm ![1, 0, 9, 5, 8, 3, 6, 7, 4, 2, 10, 11] (by decide),
    degreeTwelveTwoShallowPerm ![1, 0, 9, 5, 10, 3, 6, 7, 8, 2, 4, 11] (by decide),
    degreeTwelveTwoShallowPerm ![1, 0, 9, 5, 11, 3, 6, 7, 8, 2, 10, 4] (by decide),
    degreeTwelveTwoShallowPerm ![1, 0, 9, 6, 5, 4, 3, 7, 8, 2, 10, 11] (by decide),
    degreeTwelveTwoShallowPerm ![1, 0, 9, 7, 5, 4, 6, 3, 8, 2, 10, 11] (by decide),
    degreeTwelveTwoShallowPerm ![1, 0, 9, 8, 5, 4, 6, 7, 3, 2, 10, 11] (by decide),
    degreeTwelveTwoShallowPerm ![1, 0, 9, 10, 5, 4, 6, 7, 8, 2, 3, 11] (by decide),
    degreeTwelveTwoShallowPerm ![1, 0, 9, 11, 5, 4, 6, 7, 8, 2, 10, 3] (by decide)
  ]

def degreeTwelveTwoShallowBlock14 : List (Equiv.Perm (Fin 12)) :=
  [
    degreeTwelveTwoShallowPerm ![1, 0, 10, 3, 4, 5, 6, 7, 8, 9, 2, 11] (by decide),
    degreeTwelveTwoShallowPerm ![1, 0, 10, 4, 3, 6, 5, 7, 8, 9, 2, 11] (by decide),
    degreeTwelveTwoShallowPerm ![1, 0, 10, 4, 3, 7, 6, 5, 8, 9, 2, 11] (by decide),
    degreeTwelveTwoShallowPerm ![1, 0, 10, 4, 3, 8, 6, 7, 5, 9, 2, 11] (by decide),
    degreeTwelveTwoShallowPerm ![1, 0, 10, 4, 3, 9, 6, 7, 8, 5, 2, 11] (by decide),
    degreeTwelveTwoShallowPerm ![1, 0, 10, 4, 3, 11, 6, 7, 8, 9, 2, 5] (by decide),
    degreeTwelveTwoShallowPerm ![1, 0, 10, 5, 6, 3, 4, 7, 8, 9, 2, 11] (by decide),
    degreeTwelveTwoShallowPerm ![1, 0, 10, 5, 7, 3, 6, 4, 8, 9, 2, 11] (by decide)
  ]

def degreeTwelveTwoShallowBlock15 : List (Equiv.Perm (Fin 12)) :=
  [
    degreeTwelveTwoShallowPerm ![1, 0, 10, 5, 8, 3, 6, 7, 4, 9, 2, 11] (by decide),
    degreeTwelveTwoShallowPerm ![1, 0, 10, 5, 9, 3, 6, 7, 8, 4, 2, 11] (by decide),
    degreeTwelveTwoShallowPerm ![1, 0, 10, 5, 11, 3, 6, 7, 8, 9, 2, 4] (by decide),
    degreeTwelveTwoShallowPerm ![1, 0, 10, 6, 5, 4, 3, 7, 8, 9, 2, 11] (by decide),
    degreeTwelveTwoShallowPerm ![1, 0, 10, 7, 5, 4, 6, 3, 8, 9, 2, 11] (by decide),
    degreeTwelveTwoShallowPerm ![1, 0, 10, 8, 5, 4, 6, 7, 3, 9, 2, 11] (by decide),
    degreeTwelveTwoShallowPerm ![1, 0, 10, 9, 5, 4, 6, 7, 8, 3, 2, 11] (by decide),
    degreeTwelveTwoShallowPerm ![1, 0, 10, 11, 5, 4, 6, 7, 8, 9, 2, 3] (by decide)
  ]

def degreeTwelveTwoShallowBlock16 : List (Equiv.Perm (Fin 12)) :=
  [
    degreeTwelveTwoShallowPerm ![1, 0, 11, 3, 4, 5, 6, 7, 8, 9, 10, 2] (by decide),
    degreeTwelveTwoShallowPerm ![1, 0, 11, 4, 3, 6, 5, 7, 8, 9, 10, 2] (by decide),
    degreeTwelveTwoShallowPerm ![1, 0, 11, 4, 3, 7, 6, 5, 8, 9, 10, 2] (by decide),
    degreeTwelveTwoShallowPerm ![1, 0, 11, 4, 3, 8, 6, 7, 5, 9, 10, 2] (by decide),
    degreeTwelveTwoShallowPerm ![1, 0, 11, 4, 3, 9, 6, 7, 8, 5, 10, 2] (by decide),
    degreeTwelveTwoShallowPerm ![1, 0, 11, 4, 3, 10, 6, 7, 8, 9, 5, 2] (by decide),
    degreeTwelveTwoShallowPerm ![1, 0, 11, 5, 6, 3, 4, 7, 8, 9, 10, 2] (by decide),
    degreeTwelveTwoShallowPerm ![1, 0, 11, 5, 7, 3, 6, 4, 8, 9, 10, 2] (by decide)
  ]

def degreeTwelveTwoShallowBlock17 : List (Equiv.Perm (Fin 12)) :=
  [
    degreeTwelveTwoShallowPerm ![1, 0, 11, 5, 8, 3, 6, 7, 4, 9, 10, 2] (by decide),
    degreeTwelveTwoShallowPerm ![1, 0, 11, 5, 9, 3, 6, 7, 8, 4, 10, 2] (by decide),
    degreeTwelveTwoShallowPerm ![1, 0, 11, 5, 10, 3, 6, 7, 8, 9, 4, 2] (by decide),
    degreeTwelveTwoShallowPerm ![1, 0, 11, 6, 5, 4, 3, 7, 8, 9, 10, 2] (by decide),
    degreeTwelveTwoShallowPerm ![1, 0, 11, 7, 5, 4, 6, 3, 8, 9, 10, 2] (by decide),
    degreeTwelveTwoShallowPerm ![1, 0, 11, 8, 5, 4, 6, 7, 3, 9, 10, 2] (by decide),
    degreeTwelveTwoShallowPerm ![1, 0, 11, 9, 5, 4, 6, 7, 8, 3, 10, 2] (by decide),
    degreeTwelveTwoShallowPerm ![1, 0, 11, 10, 5, 4, 6, 7, 8, 9, 3, 2] (by decide)
  ]

def degreeTwelveTwoShallowBlock18 : List (Equiv.Perm (Fin 12)) :=
  [
    degreeTwelveTwoShallowPerm ![2, 6, 0, 3, 4, 5, 1, 7, 8, 9, 10, 11] (by decide),
    degreeTwelveTwoShallowPerm ![2, 6, 0, 4, 3, 7, 1, 5, 8, 9, 10, 11] (by decide),
    degreeTwelveTwoShallowPerm ![2, 6, 0, 4, 3, 8, 1, 7, 5, 9, 10, 11] (by decide),
    degreeTwelveTwoShallowPerm ![2, 6, 0, 4, 3, 9, 1, 7, 8, 5, 10, 11] (by decide),
    degreeTwelveTwoShallowPerm ![2, 6, 0, 4, 3, 10, 1, 7, 8, 9, 5, 11] (by decide),
    degreeTwelveTwoShallowPerm ![2, 6, 0, 4, 3, 11, 1, 7, 8, 9, 10, 5] (by decide),
    degreeTwelveTwoShallowPerm ![2, 6, 0, 5, 7, 3, 1, 4, 8, 9, 10, 11] (by decide),
    degreeTwelveTwoShallowPerm ![2, 6, 0, 5, 8, 3, 1, 7, 4, 9, 10, 11] (by decide)
  ]

def degreeTwelveTwoShallowBlock19 : List (Equiv.Perm (Fin 12)) :=
  [
    degreeTwelveTwoShallowPerm ![2, 6, 0, 5, 9, 3, 1, 7, 8, 4, 10, 11] (by decide),
    degreeTwelveTwoShallowPerm ![2, 6, 0, 5, 10, 3, 1, 7, 8, 9, 4, 11] (by decide),
    degreeTwelveTwoShallowPerm ![2, 6, 0, 5, 11, 3, 1, 7, 8, 9, 10, 4] (by decide),
    degreeTwelveTwoShallowPerm ![2, 6, 0, 7, 5, 4, 1, 3, 8, 9, 10, 11] (by decide),
    degreeTwelveTwoShallowPerm ![2, 6, 0, 8, 5, 4, 1, 7, 3, 9, 10, 11] (by decide),
    degreeTwelveTwoShallowPerm ![2, 6, 0, 9, 5, 4, 1, 7, 8, 3, 10, 11] (by decide),
    degreeTwelveTwoShallowPerm ![2, 6, 0, 10, 5, 4, 1, 7, 8, 9, 3, 11] (by decide),
    degreeTwelveTwoShallowPerm ![2, 6, 0, 11, 5, 4, 1, 7, 8, 9, 10, 3] (by decide)
  ]

def degreeTwelveTwoShallowBlock20 : List (Equiv.Perm (Fin 12)) :=
  [
    degreeTwelveTwoShallowPerm ![2, 7, 0, 3, 4, 5, 6, 1, 8, 9, 10, 11] (by decide),
    degreeTwelveTwoShallowPerm ![2, 7, 0, 4, 3, 6, 5, 1, 8, 9, 10, 11] (by decide),
    degreeTwelveTwoShallowPerm ![2, 7, 0, 4, 3, 8, 6, 1, 5, 9, 10, 11] (by decide),
    degreeTwelveTwoShallowPerm ![2, 7, 0, 4, 3, 9, 6, 1, 8, 5, 10, 11] (by decide),
    degreeTwelveTwoShallowPerm ![2, 7, 0, 4, 3, 10, 6, 1, 8, 9, 5, 11] (by decide),
    degreeTwelveTwoShallowPerm ![2, 7, 0, 4, 3, 11, 6, 1, 8, 9, 10, 5] (by decide),
    degreeTwelveTwoShallowPerm ![2, 7, 0, 5, 6, 3, 4, 1, 8, 9, 10, 11] (by decide),
    degreeTwelveTwoShallowPerm ![2, 7, 0, 5, 8, 3, 6, 1, 4, 9, 10, 11] (by decide)
  ]

def degreeTwelveTwoShallowBlock21 : List (Equiv.Perm (Fin 12)) :=
  [
    degreeTwelveTwoShallowPerm ![2, 7, 0, 5, 9, 3, 6, 1, 8, 4, 10, 11] (by decide),
    degreeTwelveTwoShallowPerm ![2, 7, 0, 5, 10, 3, 6, 1, 8, 9, 4, 11] (by decide),
    degreeTwelveTwoShallowPerm ![2, 7, 0, 5, 11, 3, 6, 1, 8, 9, 10, 4] (by decide),
    degreeTwelveTwoShallowPerm ![2, 7, 0, 6, 5, 4, 3, 1, 8, 9, 10, 11] (by decide),
    degreeTwelveTwoShallowPerm ![2, 7, 0, 8, 5, 4, 6, 1, 3, 9, 10, 11] (by decide),
    degreeTwelveTwoShallowPerm ![2, 7, 0, 9, 5, 4, 6, 1, 8, 3, 10, 11] (by decide),
    degreeTwelveTwoShallowPerm ![2, 7, 0, 10, 5, 4, 6, 1, 8, 9, 3, 11] (by decide),
    degreeTwelveTwoShallowPerm ![2, 7, 0, 11, 5, 4, 6, 1, 8, 9, 10, 3] (by decide)
  ]

def degreeTwelveTwoShallowBlock22 : List (Equiv.Perm (Fin 12)) :=
  [
    degreeTwelveTwoShallowPerm ![2, 8, 0, 3, 4, 5, 6, 7, 1, 9, 10, 11] (by decide),
    degreeTwelveTwoShallowPerm ![2, 8, 0, 4, 3, 6, 5, 7, 1, 9, 10, 11] (by decide),
    degreeTwelveTwoShallowPerm ![2, 8, 0, 4, 3, 7, 6, 5, 1, 9, 10, 11] (by decide),
    degreeTwelveTwoShallowPerm ![2, 8, 0, 4, 3, 9, 6, 7, 1, 5, 10, 11] (by decide),
    degreeTwelveTwoShallowPerm ![2, 8, 0, 4, 3, 10, 6, 7, 1, 9, 5, 11] (by decide),
    degreeTwelveTwoShallowPerm ![2, 8, 0, 4, 3, 11, 6, 7, 1, 9, 10, 5] (by decide),
    degreeTwelveTwoShallowPerm ![2, 8, 0, 5, 6, 3, 4, 7, 1, 9, 10, 11] (by decide),
    degreeTwelveTwoShallowPerm ![2, 8, 0, 5, 7, 3, 6, 4, 1, 9, 10, 11] (by decide)
  ]

def degreeTwelveTwoShallowBlock23 : List (Equiv.Perm (Fin 12)) :=
  [
    degreeTwelveTwoShallowPerm ![2, 8, 0, 5, 9, 3, 6, 7, 1, 4, 10, 11] (by decide),
    degreeTwelveTwoShallowPerm ![2, 8, 0, 5, 10, 3, 6, 7, 1, 9, 4, 11] (by decide),
    degreeTwelveTwoShallowPerm ![2, 8, 0, 5, 11, 3, 6, 7, 1, 9, 10, 4] (by decide),
    degreeTwelveTwoShallowPerm ![2, 8, 0, 6, 5, 4, 3, 7, 1, 9, 10, 11] (by decide),
    degreeTwelveTwoShallowPerm ![2, 8, 0, 7, 5, 4, 6, 3, 1, 9, 10, 11] (by decide),
    degreeTwelveTwoShallowPerm ![2, 8, 0, 9, 5, 4, 6, 7, 1, 3, 10, 11] (by decide),
    degreeTwelveTwoShallowPerm ![2, 8, 0, 10, 5, 4, 6, 7, 1, 9, 3, 11] (by decide),
    degreeTwelveTwoShallowPerm ![2, 8, 0, 11, 5, 4, 6, 7, 1, 9, 10, 3] (by decide)
  ]

def degreeTwelveTwoShallowBlock24 : List (Equiv.Perm (Fin 12)) :=
  [
    degreeTwelveTwoShallowPerm ![2, 9, 0, 3, 4, 5, 6, 7, 8, 1, 10, 11] (by decide),
    degreeTwelveTwoShallowPerm ![2, 9, 0, 4, 3, 6, 5, 7, 8, 1, 10, 11] (by decide),
    degreeTwelveTwoShallowPerm ![2, 9, 0, 4, 3, 7, 6, 5, 8, 1, 10, 11] (by decide),
    degreeTwelveTwoShallowPerm ![2, 9, 0, 4, 3, 8, 6, 7, 5, 1, 10, 11] (by decide),
    degreeTwelveTwoShallowPerm ![2, 9, 0, 4, 3, 10, 6, 7, 8, 1, 5, 11] (by decide),
    degreeTwelveTwoShallowPerm ![2, 9, 0, 4, 3, 11, 6, 7, 8, 1, 10, 5] (by decide),
    degreeTwelveTwoShallowPerm ![2, 9, 0, 5, 6, 3, 4, 7, 8, 1, 10, 11] (by decide),
    degreeTwelveTwoShallowPerm ![2, 9, 0, 5, 7, 3, 6, 4, 8, 1, 10, 11] (by decide)
  ]

def degreeTwelveTwoShallowBlock25 : List (Equiv.Perm (Fin 12)) :=
  [
    degreeTwelveTwoShallowPerm ![2, 9, 0, 5, 8, 3, 6, 7, 4, 1, 10, 11] (by decide),
    degreeTwelveTwoShallowPerm ![2, 9, 0, 5, 10, 3, 6, 7, 8, 1, 4, 11] (by decide),
    degreeTwelveTwoShallowPerm ![2, 9, 0, 5, 11, 3, 6, 7, 8, 1, 10, 4] (by decide),
    degreeTwelveTwoShallowPerm ![2, 9, 0, 6, 5, 4, 3, 7, 8, 1, 10, 11] (by decide),
    degreeTwelveTwoShallowPerm ![2, 9, 0, 7, 5, 4, 6, 3, 8, 1, 10, 11] (by decide),
    degreeTwelveTwoShallowPerm ![2, 9, 0, 8, 5, 4, 6, 7, 3, 1, 10, 11] (by decide),
    degreeTwelveTwoShallowPerm ![2, 9, 0, 10, 5, 4, 6, 7, 8, 1, 3, 11] (by decide),
    degreeTwelveTwoShallowPerm ![2, 9, 0, 11, 5, 4, 6, 7, 8, 1, 10, 3] (by decide)
  ]

def degreeTwelveTwoShallowBlock26 : List (Equiv.Perm (Fin 12)) :=
  [
    degreeTwelveTwoShallowPerm ![2, 10, 0, 3, 4, 5, 6, 7, 8, 9, 1, 11] (by decide),
    degreeTwelveTwoShallowPerm ![2, 10, 0, 4, 3, 6, 5, 7, 8, 9, 1, 11] (by decide),
    degreeTwelveTwoShallowPerm ![2, 10, 0, 4, 3, 7, 6, 5, 8, 9, 1, 11] (by decide),
    degreeTwelveTwoShallowPerm ![2, 10, 0, 4, 3, 8, 6, 7, 5, 9, 1, 11] (by decide),
    degreeTwelveTwoShallowPerm ![2, 10, 0, 4, 3, 9, 6, 7, 8, 5, 1, 11] (by decide),
    degreeTwelveTwoShallowPerm ![2, 10, 0, 4, 3, 11, 6, 7, 8, 9, 1, 5] (by decide),
    degreeTwelveTwoShallowPerm ![2, 10, 0, 5, 6, 3, 4, 7, 8, 9, 1, 11] (by decide),
    degreeTwelveTwoShallowPerm ![2, 10, 0, 5, 7, 3, 6, 4, 8, 9, 1, 11] (by decide)
  ]

def degreeTwelveTwoShallowBlock27 : List (Equiv.Perm (Fin 12)) :=
  [
    degreeTwelveTwoShallowPerm ![2, 10, 0, 5, 8, 3, 6, 7, 4, 9, 1, 11] (by decide),
    degreeTwelveTwoShallowPerm ![2, 10, 0, 5, 9, 3, 6, 7, 8, 4, 1, 11] (by decide),
    degreeTwelveTwoShallowPerm ![2, 10, 0, 5, 11, 3, 6, 7, 8, 9, 1, 4] (by decide),
    degreeTwelveTwoShallowPerm ![2, 10, 0, 6, 5, 4, 3, 7, 8, 9, 1, 11] (by decide),
    degreeTwelveTwoShallowPerm ![2, 10, 0, 7, 5, 4, 6, 3, 8, 9, 1, 11] (by decide),
    degreeTwelveTwoShallowPerm ![2, 10, 0, 8, 5, 4, 6, 7, 3, 9, 1, 11] (by decide),
    degreeTwelveTwoShallowPerm ![2, 10, 0, 9, 5, 4, 6, 7, 8, 3, 1, 11] (by decide),
    degreeTwelveTwoShallowPerm ![2, 10, 0, 11, 5, 4, 6, 7, 8, 9, 1, 3] (by decide)
  ]

def degreeTwelveTwoShallowBlock28 : List (Equiv.Perm (Fin 12)) :=
  [
    degreeTwelveTwoShallowPerm ![2, 11, 0, 3, 4, 5, 6, 7, 8, 9, 10, 1] (by decide),
    degreeTwelveTwoShallowPerm ![2, 11, 0, 4, 3, 6, 5, 7, 8, 9, 10, 1] (by decide),
    degreeTwelveTwoShallowPerm ![2, 11, 0, 4, 3, 7, 6, 5, 8, 9, 10, 1] (by decide),
    degreeTwelveTwoShallowPerm ![2, 11, 0, 4, 3, 8, 6, 7, 5, 9, 10, 1] (by decide),
    degreeTwelveTwoShallowPerm ![2, 11, 0, 4, 3, 9, 6, 7, 8, 5, 10, 1] (by decide),
    degreeTwelveTwoShallowPerm ![2, 11, 0, 4, 3, 10, 6, 7, 8, 9, 5, 1] (by decide),
    degreeTwelveTwoShallowPerm ![2, 11, 0, 5, 6, 3, 4, 7, 8, 9, 10, 1] (by decide),
    degreeTwelveTwoShallowPerm ![2, 11, 0, 5, 7, 3, 6, 4, 8, 9, 10, 1] (by decide)
  ]

def degreeTwelveTwoShallowBlock29 : List (Equiv.Perm (Fin 12)) :=
  [
    degreeTwelveTwoShallowPerm ![2, 11, 0, 5, 8, 3, 6, 7, 4, 9, 10, 1] (by decide),
    degreeTwelveTwoShallowPerm ![2, 11, 0, 5, 9, 3, 6, 7, 8, 4, 10, 1] (by decide),
    degreeTwelveTwoShallowPerm ![2, 11, 0, 5, 10, 3, 6, 7, 8, 9, 4, 1] (by decide),
    degreeTwelveTwoShallowPerm ![2, 11, 0, 6, 5, 4, 3, 7, 8, 9, 10, 1] (by decide),
    degreeTwelveTwoShallowPerm ![2, 11, 0, 7, 5, 4, 6, 3, 8, 9, 10, 1] (by decide),
    degreeTwelveTwoShallowPerm ![2, 11, 0, 8, 5, 4, 6, 7, 3, 9, 10, 1] (by decide),
    degreeTwelveTwoShallowPerm ![2, 11, 0, 9, 5, 4, 6, 7, 8, 3, 10, 1] (by decide),
    degreeTwelveTwoShallowPerm ![2, 11, 0, 10, 5, 4, 6, 7, 8, 9, 3, 1] (by decide)
  ]

def degreeTwelveTwoShallowBlock30 : List (Equiv.Perm (Fin 12)) :=
  [
    degreeTwelveTwoShallowPerm ![3, 1, 5, 0, 4, 2, 6, 7, 8, 9, 10, 11] (by decide)
  ]

def degreeTwelveTwoShallowBlock31 : List (Equiv.Perm (Fin 12)) :=
  [
    degreeTwelveTwoShallowPerm ![3, 4, 2, 0, 1, 5, 6, 7, 8, 9, 10, 11] (by decide)
  ]

def degreeTwelveTwoShallowBlock32 : List (Equiv.Perm (Fin 12)) :=
  [
    degreeTwelveTwoShallowPerm ![4, 1, 3, 2, 0, 5, 6, 7, 8, 9, 10, 11] (by decide)
  ]

def degreeTwelveTwoShallowBlock33 : List (Equiv.Perm (Fin 12)) :=
  [
    degreeTwelveTwoShallowPerm ![4, 5, 2, 3, 0, 1, 6, 7, 8, 9, 10, 11] (by decide)
  ]

def degreeTwelveTwoShallowBlock34 : List (Equiv.Perm (Fin 12)) :=
  [
    degreeTwelveTwoShallowPerm ![5, 1, 4, 3, 2, 0, 6, 7, 8, 9, 10, 11] (by decide)
  ]

def degreeTwelveTwoShallowBlock35 : List (Equiv.Perm (Fin 12)) :=
  [
    degreeTwelveTwoShallowPerm ![5, 3, 2, 1, 4, 0, 6, 7, 8, 9, 10, 11] (by decide)
  ]

def degreeTwelveTwoShallowBlock36 : List (Equiv.Perm (Fin 12)) :=
  [
    degreeTwelveTwoShallowPerm ![6, 2, 1, 3, 4, 5, 0, 7, 8, 9, 10, 11] (by decide),
    degreeTwelveTwoShallowPerm ![6, 2, 1, 4, 3, 7, 0, 5, 8, 9, 10, 11] (by decide),
    degreeTwelveTwoShallowPerm ![6, 2, 1, 4, 3, 8, 0, 7, 5, 9, 10, 11] (by decide),
    degreeTwelveTwoShallowPerm ![6, 2, 1, 4, 3, 9, 0, 7, 8, 5, 10, 11] (by decide),
    degreeTwelveTwoShallowPerm ![6, 2, 1, 4, 3, 10, 0, 7, 8, 9, 5, 11] (by decide),
    degreeTwelveTwoShallowPerm ![6, 2, 1, 4, 3, 11, 0, 7, 8, 9, 10, 5] (by decide),
    degreeTwelveTwoShallowPerm ![6, 2, 1, 5, 7, 3, 0, 4, 8, 9, 10, 11] (by decide),
    degreeTwelveTwoShallowPerm ![6, 2, 1, 5, 8, 3, 0, 7, 4, 9, 10, 11] (by decide)
  ]

def degreeTwelveTwoShallowBlock37 : List (Equiv.Perm (Fin 12)) :=
  [
    degreeTwelveTwoShallowPerm ![6, 2, 1, 5, 9, 3, 0, 7, 8, 4, 10, 11] (by decide),
    degreeTwelveTwoShallowPerm ![6, 2, 1, 5, 10, 3, 0, 7, 8, 9, 4, 11] (by decide),
    degreeTwelveTwoShallowPerm ![6, 2, 1, 5, 11, 3, 0, 7, 8, 9, 10, 4] (by decide),
    degreeTwelveTwoShallowPerm ![6, 2, 1, 7, 5, 4, 0, 3, 8, 9, 10, 11] (by decide),
    degreeTwelveTwoShallowPerm ![6, 2, 1, 8, 5, 4, 0, 7, 3, 9, 10, 11] (by decide),
    degreeTwelveTwoShallowPerm ![6, 2, 1, 9, 5, 4, 0, 7, 8, 3, 10, 11] (by decide),
    degreeTwelveTwoShallowPerm ![6, 2, 1, 10, 5, 4, 0, 7, 8, 9, 3, 11] (by decide),
    degreeTwelveTwoShallowPerm ![6, 2, 1, 11, 5, 4, 0, 7, 8, 9, 10, 3] (by decide)
  ]

def degreeTwelveTwoShallowBlock38 : List (Equiv.Perm (Fin 12)) :=
  [
    degreeTwelveTwoShallowPerm ![7, 2, 1, 3, 4, 5, 6, 0, 8, 9, 10, 11] (by decide),
    degreeTwelveTwoShallowPerm ![7, 2, 1, 4, 3, 6, 5, 0, 8, 9, 10, 11] (by decide),
    degreeTwelveTwoShallowPerm ![7, 2, 1, 4, 3, 8, 6, 0, 5, 9, 10, 11] (by decide),
    degreeTwelveTwoShallowPerm ![7, 2, 1, 4, 3, 9, 6, 0, 8, 5, 10, 11] (by decide),
    degreeTwelveTwoShallowPerm ![7, 2, 1, 4, 3, 10, 6, 0, 8, 9, 5, 11] (by decide),
    degreeTwelveTwoShallowPerm ![7, 2, 1, 4, 3, 11, 6, 0, 8, 9, 10, 5] (by decide),
    degreeTwelveTwoShallowPerm ![7, 2, 1, 5, 6, 3, 4, 0, 8, 9, 10, 11] (by decide),
    degreeTwelveTwoShallowPerm ![7, 2, 1, 5, 8, 3, 6, 0, 4, 9, 10, 11] (by decide)
  ]

def degreeTwelveTwoShallowBlock39 : List (Equiv.Perm (Fin 12)) :=
  [
    degreeTwelveTwoShallowPerm ![7, 2, 1, 5, 9, 3, 6, 0, 8, 4, 10, 11] (by decide),
    degreeTwelveTwoShallowPerm ![7, 2, 1, 5, 10, 3, 6, 0, 8, 9, 4, 11] (by decide),
    degreeTwelveTwoShallowPerm ![7, 2, 1, 5, 11, 3, 6, 0, 8, 9, 10, 4] (by decide),
    degreeTwelveTwoShallowPerm ![7, 2, 1, 6, 5, 4, 3, 0, 8, 9, 10, 11] (by decide),
    degreeTwelveTwoShallowPerm ![7, 2, 1, 8, 5, 4, 6, 0, 3, 9, 10, 11] (by decide),
    degreeTwelveTwoShallowPerm ![7, 2, 1, 9, 5, 4, 6, 0, 8, 3, 10, 11] (by decide),
    degreeTwelveTwoShallowPerm ![7, 2, 1, 10, 5, 4, 6, 0, 8, 9, 3, 11] (by decide),
    degreeTwelveTwoShallowPerm ![7, 2, 1, 11, 5, 4, 6, 0, 8, 9, 10, 3] (by decide)
  ]

def degreeTwelveTwoShallowBlock40 : List (Equiv.Perm (Fin 12)) :=
  [
    degreeTwelveTwoShallowPerm ![8, 2, 1, 3, 4, 5, 6, 7, 0, 9, 10, 11] (by decide),
    degreeTwelveTwoShallowPerm ![8, 2, 1, 4, 3, 6, 5, 7, 0, 9, 10, 11] (by decide),
    degreeTwelveTwoShallowPerm ![8, 2, 1, 4, 3, 7, 6, 5, 0, 9, 10, 11] (by decide),
    degreeTwelveTwoShallowPerm ![8, 2, 1, 4, 3, 9, 6, 7, 0, 5, 10, 11] (by decide),
    degreeTwelveTwoShallowPerm ![8, 2, 1, 4, 3, 10, 6, 7, 0, 9, 5, 11] (by decide),
    degreeTwelveTwoShallowPerm ![8, 2, 1, 4, 3, 11, 6, 7, 0, 9, 10, 5] (by decide),
    degreeTwelveTwoShallowPerm ![8, 2, 1, 5, 6, 3, 4, 7, 0, 9, 10, 11] (by decide),
    degreeTwelveTwoShallowPerm ![8, 2, 1, 5, 7, 3, 6, 4, 0, 9, 10, 11] (by decide)
  ]

def degreeTwelveTwoShallowBlock41 : List (Equiv.Perm (Fin 12)) :=
  [
    degreeTwelveTwoShallowPerm ![8, 2, 1, 5, 9, 3, 6, 7, 0, 4, 10, 11] (by decide),
    degreeTwelveTwoShallowPerm ![8, 2, 1, 5, 10, 3, 6, 7, 0, 9, 4, 11] (by decide),
    degreeTwelveTwoShallowPerm ![8, 2, 1, 5, 11, 3, 6, 7, 0, 9, 10, 4] (by decide),
    degreeTwelveTwoShallowPerm ![8, 2, 1, 6, 5, 4, 3, 7, 0, 9, 10, 11] (by decide),
    degreeTwelveTwoShallowPerm ![8, 2, 1, 7, 5, 4, 6, 3, 0, 9, 10, 11] (by decide),
    degreeTwelveTwoShallowPerm ![8, 2, 1, 9, 5, 4, 6, 7, 0, 3, 10, 11] (by decide),
    degreeTwelveTwoShallowPerm ![8, 2, 1, 10, 5, 4, 6, 7, 0, 9, 3, 11] (by decide),
    degreeTwelveTwoShallowPerm ![8, 2, 1, 11, 5, 4, 6, 7, 0, 9, 10, 3] (by decide)
  ]

def degreeTwelveTwoShallowBlock42 : List (Equiv.Perm (Fin 12)) :=
  [
    degreeTwelveTwoShallowPerm ![9, 2, 1, 3, 4, 5, 6, 7, 8, 0, 10, 11] (by decide),
    degreeTwelveTwoShallowPerm ![9, 2, 1, 4, 3, 6, 5, 7, 8, 0, 10, 11] (by decide),
    degreeTwelveTwoShallowPerm ![9, 2, 1, 4, 3, 7, 6, 5, 8, 0, 10, 11] (by decide),
    degreeTwelveTwoShallowPerm ![9, 2, 1, 4, 3, 8, 6, 7, 5, 0, 10, 11] (by decide),
    degreeTwelveTwoShallowPerm ![9, 2, 1, 4, 3, 10, 6, 7, 8, 0, 5, 11] (by decide),
    degreeTwelveTwoShallowPerm ![9, 2, 1, 4, 3, 11, 6, 7, 8, 0, 10, 5] (by decide),
    degreeTwelveTwoShallowPerm ![9, 2, 1, 5, 6, 3, 4, 7, 8, 0, 10, 11] (by decide),
    degreeTwelveTwoShallowPerm ![9, 2, 1, 5, 7, 3, 6, 4, 8, 0, 10, 11] (by decide)
  ]

def degreeTwelveTwoShallowBlock43 : List (Equiv.Perm (Fin 12)) :=
  [
    degreeTwelveTwoShallowPerm ![9, 2, 1, 5, 8, 3, 6, 7, 4, 0, 10, 11] (by decide),
    degreeTwelveTwoShallowPerm ![9, 2, 1, 5, 10, 3, 6, 7, 8, 0, 4, 11] (by decide),
    degreeTwelveTwoShallowPerm ![9, 2, 1, 5, 11, 3, 6, 7, 8, 0, 10, 4] (by decide),
    degreeTwelveTwoShallowPerm ![9, 2, 1, 6, 5, 4, 3, 7, 8, 0, 10, 11] (by decide),
    degreeTwelveTwoShallowPerm ![9, 2, 1, 7, 5, 4, 6, 3, 8, 0, 10, 11] (by decide),
    degreeTwelveTwoShallowPerm ![9, 2, 1, 8, 5, 4, 6, 7, 3, 0, 10, 11] (by decide),
    degreeTwelveTwoShallowPerm ![9, 2, 1, 10, 5, 4, 6, 7, 8, 0, 3, 11] (by decide),
    degreeTwelveTwoShallowPerm ![9, 2, 1, 11, 5, 4, 6, 7, 8, 0, 10, 3] (by decide)
  ]

def degreeTwelveTwoShallowBlock44 : List (Equiv.Perm (Fin 12)) :=
  [
    degreeTwelveTwoShallowPerm ![10, 2, 1, 3, 4, 5, 6, 7, 8, 9, 0, 11] (by decide),
    degreeTwelveTwoShallowPerm ![10, 2, 1, 4, 3, 6, 5, 7, 8, 9, 0, 11] (by decide),
    degreeTwelveTwoShallowPerm ![10, 2, 1, 4, 3, 7, 6, 5, 8, 9, 0, 11] (by decide),
    degreeTwelveTwoShallowPerm ![10, 2, 1, 4, 3, 8, 6, 7, 5, 9, 0, 11] (by decide),
    degreeTwelveTwoShallowPerm ![10, 2, 1, 4, 3, 9, 6, 7, 8, 5, 0, 11] (by decide),
    degreeTwelveTwoShallowPerm ![10, 2, 1, 4, 3, 11, 6, 7, 8, 9, 0, 5] (by decide),
    degreeTwelveTwoShallowPerm ![10, 2, 1, 5, 6, 3, 4, 7, 8, 9, 0, 11] (by decide),
    degreeTwelveTwoShallowPerm ![10, 2, 1, 5, 7, 3, 6, 4, 8, 9, 0, 11] (by decide)
  ]

def degreeTwelveTwoShallowBlock45 : List (Equiv.Perm (Fin 12)) :=
  [
    degreeTwelveTwoShallowPerm ![10, 2, 1, 5, 8, 3, 6, 7, 4, 9, 0, 11] (by decide),
    degreeTwelveTwoShallowPerm ![10, 2, 1, 5, 9, 3, 6, 7, 8, 4, 0, 11] (by decide),
    degreeTwelveTwoShallowPerm ![10, 2, 1, 5, 11, 3, 6, 7, 8, 9, 0, 4] (by decide),
    degreeTwelveTwoShallowPerm ![10, 2, 1, 6, 5, 4, 3, 7, 8, 9, 0, 11] (by decide),
    degreeTwelveTwoShallowPerm ![10, 2, 1, 7, 5, 4, 6, 3, 8, 9, 0, 11] (by decide),
    degreeTwelveTwoShallowPerm ![10, 2, 1, 8, 5, 4, 6, 7, 3, 9, 0, 11] (by decide),
    degreeTwelveTwoShallowPerm ![10, 2, 1, 9, 5, 4, 6, 7, 8, 3, 0, 11] (by decide),
    degreeTwelveTwoShallowPerm ![10, 2, 1, 11, 5, 4, 6, 7, 8, 9, 0, 3] (by decide)
  ]

def degreeTwelveTwoShallowBlock46 : List (Equiv.Perm (Fin 12)) :=
  [
    degreeTwelveTwoShallowPerm ![11, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10, 0] (by decide),
    degreeTwelveTwoShallowPerm ![11, 2, 1, 4, 3, 6, 5, 7, 8, 9, 10, 0] (by decide),
    degreeTwelveTwoShallowPerm ![11, 2, 1, 4, 3, 7, 6, 5, 8, 9, 10, 0] (by decide),
    degreeTwelveTwoShallowPerm ![11, 2, 1, 4, 3, 8, 6, 7, 5, 9, 10, 0] (by decide),
    degreeTwelveTwoShallowPerm ![11, 2, 1, 4, 3, 9, 6, 7, 8, 5, 10, 0] (by decide),
    degreeTwelveTwoShallowPerm ![11, 2, 1, 4, 3, 10, 6, 7, 8, 9, 5, 0] (by decide),
    degreeTwelveTwoShallowPerm ![11, 2, 1, 5, 6, 3, 4, 7, 8, 9, 10, 0] (by decide),
    degreeTwelveTwoShallowPerm ![11, 2, 1, 5, 7, 3, 6, 4, 8, 9, 10, 0] (by decide)
  ]

def degreeTwelveTwoShallowBlock47 : List (Equiv.Perm (Fin 12)) :=
  [
    degreeTwelveTwoShallowPerm ![11, 2, 1, 5, 8, 3, 6, 7, 4, 9, 10, 0] (by decide),
    degreeTwelveTwoShallowPerm ![11, 2, 1, 5, 9, 3, 6, 7, 8, 4, 10, 0] (by decide),
    degreeTwelveTwoShallowPerm ![11, 2, 1, 5, 10, 3, 6, 7, 8, 9, 4, 0] (by decide),
    degreeTwelveTwoShallowPerm ![11, 2, 1, 6, 5, 4, 3, 7, 8, 9, 10, 0] (by decide),
    degreeTwelveTwoShallowPerm ![11, 2, 1, 7, 5, 4, 6, 3, 8, 9, 10, 0] (by decide),
    degreeTwelveTwoShallowPerm ![11, 2, 1, 8, 5, 4, 6, 7, 3, 9, 10, 0] (by decide),
    degreeTwelveTwoShallowPerm ![11, 2, 1, 9, 5, 4, 6, 7, 8, 3, 10, 0] (by decide),
    degreeTwelveTwoShallowPerm ![11, 2, 1, 10, 5, 4, 6, 7, 8, 9, 3, 0] (by decide)
  ]

def degreeTwelveTwoShallowBlocks :
    Fin 48 → List (Equiv.Perm (Fin 12)) :=
  ![
    degreeTwelveTwoShallowBlock00,
    degreeTwelveTwoShallowBlock01,
    degreeTwelveTwoShallowBlock02,
    degreeTwelveTwoShallowBlock03,
    degreeTwelveTwoShallowBlock04,
    degreeTwelveTwoShallowBlock05,
    degreeTwelveTwoShallowBlock06,
    degreeTwelveTwoShallowBlock07,
    degreeTwelveTwoShallowBlock08,
    degreeTwelveTwoShallowBlock09,
    degreeTwelveTwoShallowBlock10,
    degreeTwelveTwoShallowBlock11,
    degreeTwelveTwoShallowBlock12,
    degreeTwelveTwoShallowBlock13,
    degreeTwelveTwoShallowBlock14,
    degreeTwelveTwoShallowBlock15,
    degreeTwelveTwoShallowBlock16,
    degreeTwelveTwoShallowBlock17,
    degreeTwelveTwoShallowBlock18,
    degreeTwelveTwoShallowBlock19,
    degreeTwelveTwoShallowBlock20,
    degreeTwelveTwoShallowBlock21,
    degreeTwelveTwoShallowBlock22,
    degreeTwelveTwoShallowBlock23,
    degreeTwelveTwoShallowBlock24,
    degreeTwelveTwoShallowBlock25,
    degreeTwelveTwoShallowBlock26,
    degreeTwelveTwoShallowBlock27,
    degreeTwelveTwoShallowBlock28,
    degreeTwelveTwoShallowBlock29,
    degreeTwelveTwoShallowBlock30,
    degreeTwelveTwoShallowBlock31,
    degreeTwelveTwoShallowBlock32,
    degreeTwelveTwoShallowBlock33,
    degreeTwelveTwoShallowBlock34,
    degreeTwelveTwoShallowBlock35,
    degreeTwelveTwoShallowBlock36,
    degreeTwelveTwoShallowBlock37,
    degreeTwelveTwoShallowBlock38,
    degreeTwelveTwoShallowBlock39,
    degreeTwelveTwoShallowBlock40,
    degreeTwelveTwoShallowBlock41,
    degreeTwelveTwoShallowBlock42,
    degreeTwelveTwoShallowBlock43,
    degreeTwelveTwoShallowBlock44,
    degreeTwelveTwoShallowBlock45,
    degreeTwelveTwoShallowBlock46,
    degreeTwelveTwoShallowBlock47
  ]

/-! The cover identity below is checked branch by branch (Agent Riemann, APR compaction scratch):
`compatibleInvolutions normalTwelveTwo` is unfolded once, into the twelve branches `0` fixed and
`0 ↔ c`, and each branch is compared with the matching segment of the explicit blocks in its own
declaration. A single kernel evaluation of the whole identity needs more than 7 GiB. -/

abbrev shallowR1 : List (Fin 12) := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]

/-- The first level of `compatibleInvolutions normalTwelveTwo`: `0` fixed, or `0 ↔ c`. -/
private theorem shallow_top : compatibleInvolutions normalTwelveTwo = compatibleInvolutionsAux normalTwelveTwo 12 shallowR1 1 ++
    shallowR1.flatMap (fun c => compatibleInvolutionsAux normalTwelveTwo 12 (shallowR1.erase c) (Equiv.swap 0 c * 1)) := by
  have hR : List.finRange 12 = (0 : Fin 12) :: shallowR1 := by decide
  have hp : partialCubeCompatibleB normalTwelveTwo 1 ((0 : Fin 12) :: shallowR1) = true := by decide +kernel
  unfold compatibleInvolutions
  rw [hR]
  rw [compatibleInvolutionsAux.eq_def]
  simp only [List.length_cons, hp, if_true]
  rfl

private theorem shallow_seg0 : ((List.ofFn degreeTwelveTwoShallowBlocks).flatten).take 22 = compatibleInvolutionsAux normalTwelveTwo 12 shallowR1 1 :=
  permLists_eq_of_explicitSameB _ _ (by decide +kernel)

private theorem shallow_seg1 : (((List.ofFn degreeTwelveTwoShallowBlocks).flatten).drop 22).take 96 = compatibleInvolutionsAux normalTwelveTwo 12 (shallowR1.erase 1) (Equiv.swap 0 1 * 1) :=
  permLists_eq_of_explicitSameB _ _ (by decide +kernel)

private theorem shallow_seg2 : ((((List.ofFn degreeTwelveTwoShallowBlocks).flatten).drop 22).drop 96).take 96 = compatibleInvolutionsAux normalTwelveTwo 12 (shallowR1.erase 2) (Equiv.swap 0 2 * 1) :=
  permLists_eq_of_explicitSameB _ _ (by decide +kernel)

private theorem shallow_seg3 : (((((List.ofFn degreeTwelveTwoShallowBlocks).flatten).drop 22).drop 96).drop 96).take 2 = compatibleInvolutionsAux normalTwelveTwo 12 (shallowR1.erase 3) (Equiv.swap 0 3 * 1) :=
  permLists_eq_of_explicitSameB _ _ (by decide +kernel)

private theorem shallow_seg4 : ((((((List.ofFn degreeTwelveTwoShallowBlocks).flatten).drop 22).drop 96).drop 96).drop 2).take 2 = compatibleInvolutionsAux normalTwelveTwo 12 (shallowR1.erase 4) (Equiv.swap 0 4 * 1) :=
  permLists_eq_of_explicitSameB _ _ (by decide +kernel)

private theorem shallow_seg5 : (((((((List.ofFn degreeTwelveTwoShallowBlocks).flatten).drop 22).drop 96).drop 96).drop 2).drop 2).take 2 = compatibleInvolutionsAux normalTwelveTwo 12 (shallowR1.erase 5) (Equiv.swap 0 5 * 1) :=
  permLists_eq_of_explicitSameB _ _ (by decide +kernel)

private theorem shallow_seg6 : ((((((((List.ofFn degreeTwelveTwoShallowBlocks).flatten).drop 22).drop 96).drop 96).drop 2).drop 2).drop 2).take 16 = compatibleInvolutionsAux normalTwelveTwo 12 (shallowR1.erase 6) (Equiv.swap 0 6 * 1) :=
  permLists_eq_of_explicitSameB _ _ (by decide +kernel)

private theorem shallow_seg7 : (((((((((List.ofFn degreeTwelveTwoShallowBlocks).flatten).drop 22).drop 96).drop 96).drop 2).drop 2).drop 2).drop 16).take 16 = compatibleInvolutionsAux normalTwelveTwo 12 (shallowR1.erase 7) (Equiv.swap 0 7 * 1) :=
  permLists_eq_of_explicitSameB _ _ (by decide +kernel)

private theorem shallow_seg8 : ((((((((((List.ofFn degreeTwelveTwoShallowBlocks).flatten).drop 22).drop 96).drop 96).drop 2).drop 2).drop 2).drop 16).drop 16).take 16 = compatibleInvolutionsAux normalTwelveTwo 12 (shallowR1.erase 8) (Equiv.swap 0 8 * 1) :=
  permLists_eq_of_explicitSameB _ _ (by decide +kernel)

private theorem shallow_seg9 : (((((((((((List.ofFn degreeTwelveTwoShallowBlocks).flatten).drop 22).drop 96).drop 96).drop 2).drop 2).drop 2).drop 16).drop 16).drop 16).take 16 = compatibleInvolutionsAux normalTwelveTwo 12 (shallowR1.erase 9) (Equiv.swap 0 9 * 1) :=
  permLists_eq_of_explicitSameB _ _ (by decide +kernel)

private theorem shallow_seg10 : ((((((((((((List.ofFn degreeTwelveTwoShallowBlocks).flatten).drop 22).drop 96).drop 96).drop 2).drop 2).drop 2).drop 16).drop 16).drop 16).drop 16).take 16 = compatibleInvolutionsAux normalTwelveTwo 12 (shallowR1.erase 10) (Equiv.swap 0 10 * 1) :=
  permLists_eq_of_explicitSameB _ _ (by decide +kernel)

private theorem shallow_seg11 : (((((((((((((List.ofFn degreeTwelveTwoShallowBlocks).flatten).drop 22).drop 96).drop 96).drop 2).drop 2).drop 2).drop 16).drop 16).drop 16).drop 16).drop 16).take 16 = compatibleInvolutionsAux normalTwelveTwo 12 (shallowR1.erase 11) (Equiv.swap 0 11 * 1) :=
  permLists_eq_of_explicitSameB _ _ (by decide +kernel)

private theorem shallow_tail_nil : (((((((((((((List.ofFn degreeTwelveTwoShallowBlocks).flatten).drop 22).drop 96).drop 96).drop 2).drop 2).drop 2).drop 16).drop 16).drop 16).drop 16).drop 16).drop 16 = [] := by decide +kernel

private theorem shallow_split_of {α : Type*} (l a rest : List α) (n : ℕ) (h1 : l.take n = a) (h2 : l.drop n = rest) :
    l = a ++ rest := by rw [← h1, ← h2, List.take_append_drop]

theorem degreeTwelve_normalTwo_shallowBlocks_cover :
    (List.ofFn degreeTwelveTwoShallowBlocks).flatten =
      compatibleInvolutions normalTwelveTwo := by
  rw [shallow_top]
  simp only [shallowR1, List.flatMap_cons, List.flatMap_nil]
  exact (shallow_split_of _ _ _ 22 shallow_seg0 (shallow_split_of _ _ _ 96 shallow_seg1 (shallow_split_of _ _ _ 96 shallow_seg2 (shallow_split_of _ _ _ 2 shallow_seg3 (shallow_split_of _ _ _ 2 shallow_seg4 (shallow_split_of _ _ _ 2 shallow_seg5 (shallow_split_of _ _ _ 16 shallow_seg6 (shallow_split_of _ _ _ 16 shallow_seg7 (shallow_split_of _ _ _ 16 shallow_seg8 (shallow_split_of _ _ _ 16 shallow_seg9 (shallow_split_of _ _ _ 16 shallow_seg10 (shallow_split_of _ _ _ 16 shallow_seg11 shallow_tail_nil))))))))))))

end

end Submission.Section7LowIndexSearch
