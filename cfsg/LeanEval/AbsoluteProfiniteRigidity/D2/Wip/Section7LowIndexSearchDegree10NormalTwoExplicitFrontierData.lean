module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexFrontierStates

@[expose] public section

/-! Materialized terminal frontier for the difficult degree-ten normal form. -/

namespace Submission.Section7LowIndexSearch

open Submission.Section7InvolutionMatching
open Submission.Section7LowIndexModels

noncomputable section

def degreeTenNormalTwoSwapProduct {n : ℕ}
    (s : List (Fin n × Fin n)) : Equiv.Perm (Fin n) :=
  (s.reverse.map fun p => Equiv.swap p.1 p.2).prod

def degreeTenNormalTwoExplicitPerm
    (values : Fin 10 → Fin 10)
    (hinvolution : ∀ i, values (values i) = i) :
    Equiv.Perm (Fin 10) where
  toFun := values
  invFun := values
  left_inv := hinvolution
  right_inv := hinvolution

def degreeTenNormalTwoFrontierBlock00 :
    List (InvolutionFrontierState 10) :=
  [
  ⟨1, [], degreeTenNormalTwoExplicitPerm ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9] (by decide)⟩,
  ⟨3, [], degreeTenNormalTwoExplicitPerm ![0, 1, 2, 4, 3, 6, 5, 7, 8, 9] (by decide)⟩,
  ⟨3, [], degreeTenNormalTwoExplicitPerm ![0, 1, 2, 4, 3, 7, 6, 5, 8, 9] (by decide)⟩,
  ⟨3, [], degreeTenNormalTwoExplicitPerm ![0, 1, 2, 4, 3, 8, 6, 7, 5, 9] (by decide)⟩,
  ⟨3, [], degreeTenNormalTwoExplicitPerm ![0, 1, 2, 4, 3, 9, 6, 7, 8, 5] (by decide)⟩,
  ⟨3, [], degreeTenNormalTwoExplicitPerm ![0, 1, 2, 5, 6, 3, 4, 7, 8, 9] (by decide)⟩,
  ⟨3, [], degreeTenNormalTwoExplicitPerm ![0, 1, 2, 5, 7, 3, 6, 4, 8, 9] (by decide)⟩,
  ⟨3, [], degreeTenNormalTwoExplicitPerm ![0, 1, 2, 5, 8, 3, 6, 7, 4, 9] (by decide)⟩,
  ⟨3, [], degreeTenNormalTwoExplicitPerm ![0, 1, 2, 5, 9, 3, 6, 7, 8, 4] (by decide)⟩,
  ⟨3, [], degreeTenNormalTwoExplicitPerm ![0, 1, 2, 6, 5, 4, 3, 7, 8, 9] (by decide)⟩,
  ]

def degreeTenNormalTwoFrontierBlock01 :
    List (InvolutionFrontierState 10) :=
  [
  ⟨3, [], degreeTenNormalTwoExplicitPerm ![0, 1, 2, 7, 5, 4, 6, 3, 8, 9] (by decide)⟩,
  ⟨3, [], degreeTenNormalTwoExplicitPerm ![0, 1, 2, 8, 5, 4, 6, 7, 3, 9] (by decide)⟩,
  ⟨3, [], degreeTenNormalTwoExplicitPerm ![0, 1, 2, 9, 5, 4, 6, 7, 8, 3] (by decide)⟩,
  ⟨3, [], degreeTenNormalTwoExplicitPerm ![0, 3, 4, 1, 2, 5, 6, 7, 8, 9] (by decide)⟩,
  ⟨3, [], degreeTenNormalTwoExplicitPerm ![0, 4, 5, 3, 1, 2, 6, 7, 8, 9] (by decide)⟩,
  ⟨3, [], degreeTenNormalTwoExplicitPerm ![0, 5, 3, 2, 4, 1, 6, 7, 8, 9] (by decide)⟩,
  ]

def degreeTenNormalTwoFrontierBlock02 :
    List (InvolutionFrontierState 10) :=
  [
  ⟨3, [], degreeTenNormalTwoExplicitPerm ![1, 0, 6, 3, 4, 5, 2, 7, 8, 9] (by decide)⟩,
  ⟨5, [], degreeTenNormalTwoExplicitPerm
    ![1, 0, 6, 4, 3, 7, 2, 5, 8, 9] (by decide)⟩,
  ⟨5, [], degreeTenNormalTwoExplicitPerm ![1, 0, 6, 4, 3, 8, 2, 7, 5, 9] (by decide)⟩,
  ⟨5, [], degreeTenNormalTwoExplicitPerm ![1, 0, 6, 4, 3, 9, 2, 7, 8, 5] (by decide)⟩,
  ⟨5, [], degreeTenNormalTwoExplicitPerm ![1, 0, 6, 5, 7, 3, 2, 4, 8, 9] (by decide)⟩,
  ⟨5, [], degreeTenNormalTwoExplicitPerm ![1, 0, 6, 5, 8, 3, 2, 7, 4, 9] (by decide)⟩,
  ⟨5, [], degreeTenNormalTwoExplicitPerm ![1, 0, 6, 5, 9, 3, 2, 7, 8, 4] (by decide)⟩,
  ⟨5, [], degreeTenNormalTwoExplicitPerm ![1, 0, 6, 7, 5, 4, 2, 3, 8, 9] (by decide)⟩,
  ⟨5, [], degreeTenNormalTwoExplicitPerm ![1, 0, 6, 8, 5, 4, 2, 7, 3, 9] (by decide)⟩,
  ⟨5, [], degreeTenNormalTwoExplicitPerm ![1, 0, 6, 9, 5, 4, 2, 7, 8, 3] (by decide)⟩,
  ]

def degreeTenNormalTwoFrontierBlock03 :
    List (InvolutionFrontierState 10) :=
  [
  ⟨3, [], degreeTenNormalTwoExplicitPerm ![1, 0, 7, 3, 4, 5, 6, 2, 8, 9] (by decide)⟩,
  ⟨5, [], degreeTenNormalTwoExplicitPerm ![1, 0, 7, 4, 3, 6, 5, 2, 8, 9] (by decide)⟩,
  ⟨5, [], degreeTenNormalTwoExplicitPerm ![1, 0, 7, 4, 3, 8, 6, 2, 5, 9] (by decide)⟩,
  ⟨5, [], degreeTenNormalTwoExplicitPerm ![1, 0, 7, 4, 3, 9, 6, 2, 8, 5] (by decide)⟩,
  ⟨5, [], degreeTenNormalTwoExplicitPerm ![1, 0, 7, 5, 6, 3, 4, 2, 8, 9] (by decide)⟩,
  ⟨5, [], degreeTenNormalTwoExplicitPerm ![1, 0, 7, 5, 8, 3, 6, 2, 4, 9] (by decide)⟩,
  ⟨5, [], degreeTenNormalTwoExplicitPerm ![1, 0, 7, 5, 9, 3, 6, 2, 8, 4] (by decide)⟩,
  ⟨5, [], degreeTenNormalTwoExplicitPerm ![1, 0, 7, 6, 5, 4, 3, 2, 8, 9] (by decide)⟩,
  ⟨5, [], degreeTenNormalTwoExplicitPerm ![1, 0, 7, 8, 5, 4, 6, 2, 3, 9] (by decide)⟩,
  ⟨5, [], degreeTenNormalTwoExplicitPerm ![1, 0, 7, 9, 5, 4, 6, 2, 8, 3] (by decide)⟩,
  ]

def degreeTenNormalTwoFrontierBlock04 :
    List (InvolutionFrontierState 10) :=
  [
  ⟨3, [], degreeTenNormalTwoExplicitPerm ![1, 0, 8, 3, 4, 5, 6, 7, 2, 9] (by decide)⟩,
  ⟨5, [], degreeTenNormalTwoExplicitPerm ![1, 0, 8, 4, 3, 6, 5, 7, 2, 9] (by decide)⟩,
  ⟨5, [], degreeTenNormalTwoExplicitPerm ![1, 0, 8, 4, 3, 7, 6, 5, 2, 9] (by decide)⟩,
  ⟨5, [], degreeTenNormalTwoExplicitPerm ![1, 0, 8, 4, 3, 9, 6, 7, 2, 5] (by decide)⟩,
  ⟨5, [], degreeTenNormalTwoExplicitPerm ![1, 0, 8, 5, 6, 3, 4, 7, 2, 9] (by decide)⟩,
  ⟨5, [], degreeTenNormalTwoExplicitPerm ![1, 0, 8, 5, 7, 3, 6, 4, 2, 9] (by decide)⟩,
  ⟨5, [], degreeTenNormalTwoExplicitPerm ![1, 0, 8, 5, 9, 3, 6, 7, 2, 4] (by decide)⟩,
  ⟨5, [], degreeTenNormalTwoExplicitPerm ![1, 0, 8, 6, 5, 4, 3, 7, 2, 9] (by decide)⟩,
  ⟨5, [], degreeTenNormalTwoExplicitPerm ![1, 0, 8, 7, 5, 4, 6, 3, 2, 9] (by decide)⟩,
  ⟨5, [], degreeTenNormalTwoExplicitPerm ![1, 0, 8, 9, 5, 4, 6, 7, 2, 3] (by decide)⟩,
  ]

def degreeTenNormalTwoFrontierBlock05 :
    List (InvolutionFrontierState 10) :=
  [
  ⟨3, [], degreeTenNormalTwoExplicitPerm ![1, 0, 9, 3, 4, 5, 6, 7, 8, 2] (by decide)⟩,
  ⟨5, [], degreeTenNormalTwoExplicitPerm ![1, 0, 9, 4, 3, 6, 5, 7, 8, 2] (by decide)⟩,
  ⟨5, [], degreeTenNormalTwoExplicitPerm ![1, 0, 9, 4, 3, 7, 6, 5, 8, 2] (by decide)⟩,
  ⟨5, [], degreeTenNormalTwoExplicitPerm ![1, 0, 9, 4, 3, 8, 6, 7, 5, 2] (by decide)⟩,
  ⟨5, [], degreeTenNormalTwoExplicitPerm ![1, 0, 9, 5, 6, 3, 4, 7, 8, 2] (by decide)⟩,
  ⟨5, [], degreeTenNormalTwoExplicitPerm ![1, 0, 9, 5, 7, 3, 6, 4, 8, 2] (by decide)⟩,
  ⟨5, [], degreeTenNormalTwoExplicitPerm ![1, 0, 9, 5, 8, 3, 6, 7, 4, 2] (by decide)⟩,
  ⟨5, [], degreeTenNormalTwoExplicitPerm ![1, 0, 9, 6, 5, 4, 3, 7, 8, 2] (by decide)⟩,
  ⟨5, [], degreeTenNormalTwoExplicitPerm ![1, 0, 9, 7, 5, 4, 6, 3, 8, 2] (by decide)⟩,
  ⟨5, [], degreeTenNormalTwoExplicitPerm ![1, 0, 9, 8, 5, 4, 6, 7, 3, 2] (by decide)⟩,
  ]

def degreeTenNormalTwoFrontierBlock06 :
    List (InvolutionFrontierState 10) :=
  [
  ⟨3, [], degreeTenNormalTwoExplicitPerm ![2, 6, 0, 3, 4, 5, 1, 7, 8, 9] (by decide)⟩,
  ⟨5, [], degreeTenNormalTwoExplicitPerm ![2, 6, 0, 4, 3, 7, 1, 5, 8, 9] (by decide)⟩,
  ⟨5, [], degreeTenNormalTwoExplicitPerm ![2, 6, 0, 4, 3, 8, 1, 7, 5, 9] (by decide)⟩,
  ⟨5, [], degreeTenNormalTwoExplicitPerm ![2, 6, 0, 4, 3, 9, 1, 7, 8, 5] (by decide)⟩,
  ⟨5, [], degreeTenNormalTwoExplicitPerm ![2, 6, 0, 5, 7, 3, 1, 4, 8, 9] (by decide)⟩,
  ⟨5, [], degreeTenNormalTwoExplicitPerm ![2, 6, 0, 5, 8, 3, 1, 7, 4, 9] (by decide)⟩,
  ⟨5, [], degreeTenNormalTwoExplicitPerm ![2, 6, 0, 5, 9, 3, 1, 7, 8, 4] (by decide)⟩,
  ⟨5, [], degreeTenNormalTwoExplicitPerm ![2, 6, 0, 7, 5, 4, 1, 3, 8, 9] (by decide)⟩,
  ⟨5, [], degreeTenNormalTwoExplicitPerm ![2, 6, 0, 8, 5, 4, 1, 7, 3, 9] (by decide)⟩,
  ⟨5, [], degreeTenNormalTwoExplicitPerm ![2, 6, 0, 9, 5, 4, 1, 7, 8, 3] (by decide)⟩,
  ]

def degreeTenNormalTwoFrontierBlock07 :
    List (InvolutionFrontierState 10) :=
  [
  ⟨3, [], degreeTenNormalTwoExplicitPerm ![2, 7, 0, 3, 4, 5, 6, 1, 8, 9] (by decide)⟩,
  ⟨5, [], degreeTenNormalTwoExplicitPerm ![2, 7, 0, 4, 3, 6, 5, 1, 8, 9] (by decide)⟩,
  ⟨5, [], degreeTenNormalTwoExplicitPerm ![2, 7, 0, 4, 3, 8, 6, 1, 5, 9] (by decide)⟩,
  ⟨5, [], degreeTenNormalTwoExplicitPerm ![2, 7, 0, 4, 3, 9, 6, 1, 8, 5] (by decide)⟩,
  ⟨5, [], degreeTenNormalTwoExplicitPerm ![2, 7, 0, 5, 6, 3, 4, 1, 8, 9] (by decide)⟩,
  ⟨5, [], degreeTenNormalTwoExplicitPerm ![2, 7, 0, 5, 8, 3, 6, 1, 4, 9] (by decide)⟩,
  ⟨5, [], degreeTenNormalTwoExplicitPerm ![2, 7, 0, 5, 9, 3, 6, 1, 8, 4] (by decide)⟩,
  ⟨5, [], degreeTenNormalTwoExplicitPerm ![2, 7, 0, 6, 5, 4, 3, 1, 8, 9] (by decide)⟩,
  ⟨5, [], degreeTenNormalTwoExplicitPerm ![2, 7, 0, 8, 5, 4, 6, 1, 3, 9] (by decide)⟩,
  ⟨5, [], degreeTenNormalTwoExplicitPerm ![2, 7, 0, 9, 5, 4, 6, 1, 8, 3] (by decide)⟩,
  ]

def degreeTenNormalTwoFrontierBlock08 :
    List (InvolutionFrontierState 10) :=
  [
  ⟨3, [], degreeTenNormalTwoExplicitPerm ![2, 8, 0, 3, 4, 5, 6, 7, 1, 9] (by decide)⟩,
  ⟨5, [], degreeTenNormalTwoExplicitPerm ![2, 8, 0, 4, 3, 6, 5, 7, 1, 9] (by decide)⟩,
  ⟨5, [], degreeTenNormalTwoExplicitPerm ![2, 8, 0, 4, 3, 7, 6, 5, 1, 9] (by decide)⟩,
  ⟨5, [], degreeTenNormalTwoExplicitPerm ![2, 8, 0, 4, 3, 9, 6, 7, 1, 5] (by decide)⟩,
  ⟨5, [], degreeTenNormalTwoExplicitPerm ![2, 8, 0, 5, 6, 3, 4, 7, 1, 9] (by decide)⟩,
  ⟨5, [], degreeTenNormalTwoExplicitPerm ![2, 8, 0, 5, 7, 3, 6, 4, 1, 9] (by decide)⟩,
  ⟨5, [], degreeTenNormalTwoExplicitPerm ![2, 8, 0, 5, 9, 3, 6, 7, 1, 4] (by decide)⟩,
  ⟨5, [], degreeTenNormalTwoExplicitPerm ![2, 8, 0, 6, 5, 4, 3, 7, 1, 9] (by decide)⟩,
  ⟨5, [], degreeTenNormalTwoExplicitPerm ![2, 8, 0, 7, 5, 4, 6, 3, 1, 9] (by decide)⟩,
  ⟨5, [], degreeTenNormalTwoExplicitPerm ![2, 8, 0, 9, 5, 4, 6, 7, 1, 3] (by decide)⟩,
  ]

def degreeTenNormalTwoFrontierBlock09 :
    List (InvolutionFrontierState 10) :=
  [
  ⟨3, [], degreeTenNormalTwoExplicitPerm ![2, 9, 0, 3, 4, 5, 6, 7, 8, 1] (by decide)⟩,
  ⟨5, [], degreeTenNormalTwoExplicitPerm ![2, 9, 0, 4, 3, 6, 5, 7, 8, 1] (by decide)⟩,
  ⟨5, [], degreeTenNormalTwoExplicitPerm ![2, 9, 0, 4, 3, 7, 6, 5, 8, 1] (by decide)⟩,
  ⟨5, [], degreeTenNormalTwoExplicitPerm ![2, 9, 0, 4, 3, 8, 6, 7, 5, 1] (by decide)⟩,
  ⟨5, [], degreeTenNormalTwoExplicitPerm ![2, 9, 0, 5, 6, 3, 4, 7, 8, 1] (by decide)⟩,
  ⟨5, [], degreeTenNormalTwoExplicitPerm ![2, 9, 0, 5, 7, 3, 6, 4, 8, 1] (by decide)⟩,
  ⟨5, [], degreeTenNormalTwoExplicitPerm ![2, 9, 0, 5, 8, 3, 6, 7, 4, 1] (by decide)⟩,
  ⟨5, [], degreeTenNormalTwoExplicitPerm ![2, 9, 0, 6, 5, 4, 3, 7, 8, 1] (by decide)⟩,
  ⟨5, [], degreeTenNormalTwoExplicitPerm ![2, 9, 0, 7, 5, 4, 6, 3, 8, 1] (by decide)⟩,
  ⟨5, [], degreeTenNormalTwoExplicitPerm ![2, 9, 0, 8, 5, 4, 6, 7, 3, 1] (by decide)⟩,
  ]

def degreeTenNormalTwoFrontierBlock10 :
    List (InvolutionFrontierState 10) :=
  [
  ⟨3, [], degreeTenNormalTwoExplicitPerm ![3, 1, 5, 0, 4, 2, 6, 7, 8, 9] (by decide)⟩,
  ⟨3, [], degreeTenNormalTwoExplicitPerm ![3, 4, 2, 0, 1, 5, 6, 7, 8, 9] (by decide)⟩,
  ⟨3, [], degreeTenNormalTwoExplicitPerm ![4, 1, 3, 2, 0, 5, 6, 7, 8, 9] (by decide)⟩,
  ⟨3, [], degreeTenNormalTwoExplicitPerm ![4, 5, 2, 3, 0, 1, 6, 7, 8, 9] (by decide)⟩,
  ⟨3, [], degreeTenNormalTwoExplicitPerm ![5, 1, 4, 3, 2, 0, 6, 7, 8, 9] (by decide)⟩,
  ⟨3, [], degreeTenNormalTwoExplicitPerm ![5, 3, 2, 1, 4, 0, 6, 7, 8, 9] (by decide)⟩,
  ]

def degreeTenNormalTwoFrontierBlock11 :
    List (InvolutionFrontierState 10) :=
  [
  ⟨3, [], degreeTenNormalTwoExplicitPerm ![6, 2, 1, 3, 4, 5, 0, 7, 8, 9] (by decide)⟩,
  ⟨5, [], degreeTenNormalTwoExplicitPerm ![6, 2, 1, 4, 3, 7, 0, 5, 8, 9] (by decide)⟩,
  ⟨5, [], degreeTenNormalTwoExplicitPerm ![6, 2, 1, 4, 3, 8, 0, 7, 5, 9] (by decide)⟩,
  ⟨5, [], degreeTenNormalTwoExplicitPerm ![6, 2, 1, 4, 3, 9, 0, 7, 8, 5] (by decide)⟩,
  ⟨5, [], degreeTenNormalTwoExplicitPerm ![6, 2, 1, 5, 7, 3, 0, 4, 8, 9] (by decide)⟩,
  ⟨5, [], degreeTenNormalTwoExplicitPerm ![6, 2, 1, 5, 8, 3, 0, 7, 4, 9] (by decide)⟩,
  ⟨5, [], degreeTenNormalTwoExplicitPerm ![6, 2, 1, 5, 9, 3, 0, 7, 8, 4] (by decide)⟩,
  ⟨5, [], degreeTenNormalTwoExplicitPerm ![6, 2, 1, 7, 5, 4, 0, 3, 8, 9] (by decide)⟩,
  ⟨5, [], degreeTenNormalTwoExplicitPerm ![6, 2, 1, 8, 5, 4, 0, 7, 3, 9] (by decide)⟩,
  ⟨5, [], degreeTenNormalTwoExplicitPerm ![6, 2, 1, 9, 5, 4, 0, 7, 8, 3] (by decide)⟩,
  ]

def degreeTenNormalTwoFrontierBlock12 :
    List (InvolutionFrontierState 10) :=
  [
  ⟨3, [], degreeTenNormalTwoExplicitPerm ![7, 2, 1, 3, 4, 5, 6, 0, 8, 9] (by decide)⟩,
  ⟨5, [], degreeTenNormalTwoExplicitPerm ![7, 2, 1, 4, 3, 6, 5, 0, 8, 9] (by decide)⟩,
  ⟨5, [], degreeTenNormalTwoExplicitPerm ![7, 2, 1, 4, 3, 8, 6, 0, 5, 9] (by decide)⟩,
  ⟨5, [], degreeTenNormalTwoExplicitPerm ![7, 2, 1, 4, 3, 9, 6, 0, 8, 5] (by decide)⟩,
  ⟨5, [], degreeTenNormalTwoExplicitPerm ![7, 2, 1, 5, 6, 3, 4, 0, 8, 9] (by decide)⟩,
  ⟨5, [], degreeTenNormalTwoExplicitPerm ![7, 2, 1, 5, 8, 3, 6, 0, 4, 9] (by decide)⟩,
  ⟨5, [], degreeTenNormalTwoExplicitPerm ![7, 2, 1, 5, 9, 3, 6, 0, 8, 4] (by decide)⟩,
  ⟨5, [], degreeTenNormalTwoExplicitPerm ![7, 2, 1, 6, 5, 4, 3, 0, 8, 9] (by decide)⟩,
  ⟨5, [], degreeTenNormalTwoExplicitPerm ![7, 2, 1, 8, 5, 4, 6, 0, 3, 9] (by decide)⟩,
  ⟨5, [], degreeTenNormalTwoExplicitPerm ![7, 2, 1, 9, 5, 4, 6, 0, 8, 3] (by decide)⟩,
  ]

def degreeTenNormalTwoFrontierBlock13 :
    List (InvolutionFrontierState 10) :=
  [
  ⟨3, [], degreeTenNormalTwoExplicitPerm ![8, 2, 1, 3, 4, 5, 6, 7, 0, 9] (by decide)⟩,
  ⟨5, [], degreeTenNormalTwoExplicitPerm ![8, 2, 1, 4, 3, 6, 5, 7, 0, 9] (by decide)⟩,
  ⟨5, [], degreeTenNormalTwoExplicitPerm ![8, 2, 1, 4, 3, 7, 6, 5, 0, 9] (by decide)⟩,
  ⟨5, [], degreeTenNormalTwoExplicitPerm ![8, 2, 1, 4, 3, 9, 6, 7, 0, 5] (by decide)⟩,
  ⟨5, [], degreeTenNormalTwoExplicitPerm ![8, 2, 1, 5, 6, 3, 4, 7, 0, 9] (by decide)⟩,
  ⟨5, [], degreeTenNormalTwoExplicitPerm ![8, 2, 1, 5, 7, 3, 6, 4, 0, 9] (by decide)⟩,
  ⟨5, [], degreeTenNormalTwoExplicitPerm ![8, 2, 1, 5, 9, 3, 6, 7, 0, 4] (by decide)⟩,
  ⟨5, [], degreeTenNormalTwoExplicitPerm ![8, 2, 1, 6, 5, 4, 3, 7, 0, 9] (by decide)⟩,
  ⟨5, [], degreeTenNormalTwoExplicitPerm ![8, 2, 1, 7, 5, 4, 6, 3, 0, 9] (by decide)⟩,
  ⟨5, [], degreeTenNormalTwoExplicitPerm ![8, 2, 1, 9, 5, 4, 6, 7, 0, 3] (by decide)⟩,
  ]

def degreeTenNormalTwoFrontierBlock14 :
    List (InvolutionFrontierState 10) :=
  [
  ⟨3, [], degreeTenNormalTwoExplicitPerm ![9, 2, 1, 3, 4, 5, 6, 7, 8, 0] (by decide)⟩,
  ⟨5, [], degreeTenNormalTwoExplicitPerm ![9, 2, 1, 4, 3, 6, 5, 7, 8, 0] (by decide)⟩,
  ⟨5, [], degreeTenNormalTwoExplicitPerm ![9, 2, 1, 4, 3, 7, 6, 5, 8, 0] (by decide)⟩,
  ⟨5, [], degreeTenNormalTwoExplicitPerm ![9, 2, 1, 4, 3, 8, 6, 7, 5, 0] (by decide)⟩,
  ⟨5, [], degreeTenNormalTwoExplicitPerm ![9, 2, 1, 5, 6, 3, 4, 7, 8, 0] (by decide)⟩,
  ⟨5, [], degreeTenNormalTwoExplicitPerm ![9, 2, 1, 5, 7, 3, 6, 4, 8, 0] (by decide)⟩,
  ⟨5, [], degreeTenNormalTwoExplicitPerm ![9, 2, 1, 5, 8, 3, 6, 7, 4, 0] (by decide)⟩,
  ⟨5, [], degreeTenNormalTwoExplicitPerm ![9, 2, 1, 6, 5, 4, 3, 7, 8, 0] (by decide)⟩,
  ⟨5, [], degreeTenNormalTwoExplicitPerm ![9, 2, 1, 7, 5, 4, 6, 3, 8, 0] (by decide)⟩,
  ⟨5, [], degreeTenNormalTwoExplicitPerm ![9, 2, 1, 8, 5, 4, 6, 7, 3, 0] (by decide)⟩,
  ]

def degreeTenNormalTwoFrontierBlocks :
    Fin 15 → List (InvolutionFrontierState 10) :=
  ![
    degreeTenNormalTwoFrontierBlock00,
    degreeTenNormalTwoFrontierBlock01,
    degreeTenNormalTwoFrontierBlock02,
    degreeTenNormalTwoFrontierBlock03,
    degreeTenNormalTwoFrontierBlock04,
    degreeTenNormalTwoFrontierBlock05,
    degreeTenNormalTwoFrontierBlock06,
    degreeTenNormalTwoFrontierBlock07,
    degreeTenNormalTwoFrontierBlock08,
    degreeTenNormalTwoFrontierBlock09,
    degreeTenNormalTwoFrontierBlock10,
    degreeTenNormalTwoFrontierBlock11,
    degreeTenNormalTwoFrontierBlock12,
    degreeTenNormalTwoFrontierBlock13,
    degreeTenNormalTwoFrontierBlock14
  ]

end

end Submission.Section7LowIndexSearch
