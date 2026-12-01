module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexFrontierStates

@[expose] public section

/-! Explicit depth-12 states for model B, chunk 7. -/

namespace Submission.Section7LowIndexSearch

open Submission.Section7InvolutionMatching
open Submission.Section7LowIndexModels

noncomputable section

def degreeTwelveModelBFrontierState448 : InvolutionFrontierState 12 :=
  ⟨7, [], (Equiv.swap 6 10 * (Equiv.swap 5 7 * (Equiv.swap 3 9 * (Equiv.swap 2 4 * (Equiv.swap 1 8 * (Equiv.swap 0 11 * 1))))))⟩

def degreeTwelveModelBFrontierState449 : InvolutionFrontierState 12 :=
  ⟨7, [], (Equiv.swap 6 10 * (Equiv.swap 4 9 * (Equiv.swap 3 7 * (Equiv.swap 2 5 * (Equiv.swap 1 8 * (Equiv.swap 0 11 * 1))))))⟩

def degreeTwelveModelBFrontierState450 : InvolutionFrontierState 12 :=
  ⟨3, [], (Equiv.swap 1 9 * (Equiv.swap 0 11 * 1))⟩

def degreeTwelveModelBFrontierState451 : InvolutionFrontierState 12 :=
  ⟨5, [], (Equiv.swap 5 7 * (Equiv.swap 4 6 * (Equiv.swap 1 9 * (Equiv.swap 0 11 * 1))))⟩

def degreeTwelveModelBFrontierState452 : InvolutionFrontierState 12 :=
  ⟨5, [], (Equiv.swap 5 8 * (Equiv.swap 4 7 * (Equiv.swap 1 9 * (Equiv.swap 0 11 * 1))))⟩

def degreeTwelveModelBFrontierState453 : InvolutionFrontierState 12 :=
  ⟨5, [], (Equiv.swap 5 6 * (Equiv.swap 4 8 * (Equiv.swap 1 9 * (Equiv.swap 0 11 * 1))))⟩

def degreeTwelveModelBFrontierState454 : InvolutionFrontierState 12 :=
  ⟨5, [], (Equiv.swap 5 8 * (Equiv.swap 3 6 * (Equiv.swap 1 9 * (Equiv.swap 0 11 * 1))))⟩

def degreeTwelveModelBFrontierState455 : InvolutionFrontierState 12 :=
  ⟨5, [], (Equiv.swap 4 7 * (Equiv.swap 3 6 * (Equiv.swap 1 9 * (Equiv.swap 0 11 * 1))))⟩

def degreeTwelveModelBFrontierState456 : InvolutionFrontierState 12 :=
  ⟨5, [], (Equiv.swap 5 6 * (Equiv.swap 3 7 * (Equiv.swap 1 9 * (Equiv.swap 0 11 * 1))))⟩

def degreeTwelveModelBFrontierState457 : InvolutionFrontierState 12 :=
  ⟨5, [], (Equiv.swap 4 8 * (Equiv.swap 3 7 * (Equiv.swap 1 9 * (Equiv.swap 0 11 * 1))))⟩

def degreeTwelveModelBFrontierState458 : InvolutionFrontierState 12 :=
  ⟨5, [], (Equiv.swap 5 7 * (Equiv.swap 3 8 * (Equiv.swap 1 9 * (Equiv.swap 0 11 * 1))))⟩

def degreeTwelveModelBFrontierState459 : InvolutionFrontierState 12 :=
  ⟨5, [], (Equiv.swap 4 6 * (Equiv.swap 3 8 * (Equiv.swap 1 9 * (Equiv.swap 0 11 * 1))))⟩

end

end Submission.Section7LowIndexSearch
