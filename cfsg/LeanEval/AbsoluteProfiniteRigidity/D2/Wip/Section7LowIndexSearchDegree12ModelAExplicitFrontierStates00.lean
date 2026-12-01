module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexFrontierStates

@[expose] public section

/-! Explicit depth-12 states for model A, chunk 0. -/

namespace Submission.Section7LowIndexSearch

open Submission.Section7InvolutionMatching
open Submission.Section7LowIndexModels

noncomputable section

def degreeTwelveModelAFrontierState000 : InvolutionFrontierState 12 :=
  ⟨1, [], 1⟩

def degreeTwelveModelAFrontierState001 : InvolutionFrontierState 12 :=
  ⟨3, [], (Equiv.swap 8 9 * (Equiv.swap 6 7 * 1))⟩

def degreeTwelveModelAFrontierState002 : InvolutionFrontierState 12 :=
  ⟨3, [], (Equiv.swap 8 10 * (Equiv.swap 6 7 * 1))⟩

def degreeTwelveModelAFrontierState003 : InvolutionFrontierState 12 :=
  ⟨3, [], (Equiv.swap 8 11 * (Equiv.swap 6 7 * 1))⟩

def degreeTwelveModelAFrontierState004 : InvolutionFrontierState 12 :=
  ⟨3, [], (Equiv.swap 7 9 * (Equiv.swap 6 8 * 1))⟩

def degreeTwelveModelAFrontierState005 : InvolutionFrontierState 12 :=
  ⟨3, [], (Equiv.swap 7 10 * (Equiv.swap 6 8 * 1))⟩

def degreeTwelveModelAFrontierState006 : InvolutionFrontierState 12 :=
  ⟨3, [], (Equiv.swap 7 11 * (Equiv.swap 6 8 * 1))⟩

def degreeTwelveModelAFrontierState007 : InvolutionFrontierState 12 :=
  ⟨3, [], (Equiv.swap 7 8 * (Equiv.swap 6 9 * 1))⟩

def degreeTwelveModelAFrontierState008 : InvolutionFrontierState 12 :=
  ⟨3, [], (Equiv.swap 7 8 * (Equiv.swap 6 10 * 1))⟩

def degreeTwelveModelAFrontierState009 : InvolutionFrontierState 12 :=
  ⟨3, [], (Equiv.swap 7 8 * (Equiv.swap 6 11 * 1))⟩

def degreeTwelveModelAFrontierState010 : InvolutionFrontierState 12 :=
  ⟨3, [], (Equiv.swap 5 7 * (Equiv.swap 4 6 * 1))⟩

def degreeTwelveModelAFrontierState011 : InvolutionFrontierState 12 :=
  ⟨3, [], (Equiv.swap 5 8 * (Equiv.swap 4 7 * 1))⟩

def degreeTwelveModelAFrontierState012 : InvolutionFrontierState 12 :=
  ⟨3, [], (Equiv.swap 5 6 * (Equiv.swap 4 8 * 1))⟩

def degreeTwelveModelAFrontierState013 : InvolutionFrontierState 12 :=
  ⟨3, [], (Equiv.swap 5 9 * (Equiv.swap 3 4 * 1))⟩

def degreeTwelveModelAFrontierState014 : InvolutionFrontierState 12 :=
  ⟨5, [], (Equiv.swap 8 10 * (Equiv.swap 6 7 * (Equiv.swap 5 9 * (Equiv.swap 3 4 * 1))))⟩

def degreeTwelveModelAFrontierState015 : InvolutionFrontierState 12 :=
  ⟨5, [], (Equiv.swap 8 11 * (Equiv.swap 6 7 * (Equiv.swap 5 9 * (Equiv.swap 3 4 * 1))))⟩

def degreeTwelveModelAFrontierState016 : InvolutionFrontierState 12 :=
  ⟨5, [], (Equiv.swap 7 10 * (Equiv.swap 6 8 * (Equiv.swap 5 9 * (Equiv.swap 3 4 * 1))))⟩

def degreeTwelveModelAFrontierState017 : InvolutionFrontierState 12 :=
  ⟨5, [], (Equiv.swap 7 11 * (Equiv.swap 6 8 * (Equiv.swap 5 9 * (Equiv.swap 3 4 * 1))))⟩

def degreeTwelveModelAFrontierState018 : InvolutionFrontierState 12 :=
  ⟨5, [], (Equiv.swap 7 8 * (Equiv.swap 6 10 * (Equiv.swap 5 9 * (Equiv.swap 3 4 * 1))))⟩

def degreeTwelveModelAFrontierState019 : InvolutionFrontierState 12 :=
  ⟨5, [], (Equiv.swap 7 8 * (Equiv.swap 6 11 * (Equiv.swap 5 9 * (Equiv.swap 3 4 * 1))))⟩

def degreeTwelveModelAFrontierState020 : InvolutionFrontierState 12 :=
  ⟨3, [], (Equiv.swap 5 10 * (Equiv.swap 3 4 * 1))⟩

def degreeTwelveModelAFrontierState021 : InvolutionFrontierState 12 :=
  ⟨5, [], (Equiv.swap 8 9 * (Equiv.swap 6 7 * (Equiv.swap 5 10 * (Equiv.swap 3 4 * 1))))⟩

def degreeTwelveModelAFrontierState022 : InvolutionFrontierState 12 :=
  ⟨5, [], (Equiv.swap 8 11 * (Equiv.swap 6 7 * (Equiv.swap 5 10 * (Equiv.swap 3 4 * 1))))⟩

def degreeTwelveModelAFrontierState023 : InvolutionFrontierState 12 :=
  ⟨5, [], (Equiv.swap 7 9 * (Equiv.swap 6 8 * (Equiv.swap 5 10 * (Equiv.swap 3 4 * 1))))⟩

def degreeTwelveModelAFrontierState024 : InvolutionFrontierState 12 :=
  ⟨5, [], (Equiv.swap 7 11 * (Equiv.swap 6 8 * (Equiv.swap 5 10 * (Equiv.swap 3 4 * 1))))⟩

def degreeTwelveModelAFrontierState025 : InvolutionFrontierState 12 :=
  ⟨5, [], (Equiv.swap 7 8 * (Equiv.swap 6 9 * (Equiv.swap 5 10 * (Equiv.swap 3 4 * 1))))⟩

def degreeTwelveModelAFrontierState026 : InvolutionFrontierState 12 :=
  ⟨5, [], (Equiv.swap 7 8 * (Equiv.swap 6 11 * (Equiv.swap 5 10 * (Equiv.swap 3 4 * 1))))⟩

def degreeTwelveModelAFrontierState027 : InvolutionFrontierState 12 :=
  ⟨3, [], (Equiv.swap 5 11 * (Equiv.swap 3 4 * 1))⟩

def degreeTwelveModelAFrontierState028 : InvolutionFrontierState 12 :=
  ⟨5, [], (Equiv.swap 8 9 * (Equiv.swap 6 7 * (Equiv.swap 5 11 * (Equiv.swap 3 4 * 1))))⟩

def degreeTwelveModelAFrontierState029 : InvolutionFrontierState 12 :=
  ⟨5, [], (Equiv.swap 8 10 * (Equiv.swap 6 7 * (Equiv.swap 5 11 * (Equiv.swap 3 4 * 1))))⟩

def degreeTwelveModelAFrontierState030 : InvolutionFrontierState 12 :=
  ⟨5, [], (Equiv.swap 7 9 * (Equiv.swap 6 8 * (Equiv.swap 5 11 * (Equiv.swap 3 4 * 1))))⟩

def degreeTwelveModelAFrontierState031 : InvolutionFrontierState 12 :=
  ⟨5, [], (Equiv.swap 7 10 * (Equiv.swap 6 8 * (Equiv.swap 5 11 * (Equiv.swap 3 4 * 1))))⟩

def degreeTwelveModelAFrontierState032 : InvolutionFrontierState 12 :=
  ⟨5, [], (Equiv.swap 7 8 * (Equiv.swap 6 9 * (Equiv.swap 5 11 * (Equiv.swap 3 4 * 1))))⟩

def degreeTwelveModelAFrontierState033 : InvolutionFrontierState 12 :=
  ⟨5, [], (Equiv.swap 7 8 * (Equiv.swap 6 10 * (Equiv.swap 5 11 * (Equiv.swap 3 4 * 1))))⟩

def degreeTwelveModelAFrontierState034 : InvolutionFrontierState 12 :=
  ⟨3, [], (Equiv.swap 4 9 * (Equiv.swap 3 5 * 1))⟩

def degreeTwelveModelAFrontierState035 : InvolutionFrontierState 12 :=
  ⟨5, [], (Equiv.swap 8 10 * (Equiv.swap 6 7 * (Equiv.swap 4 9 * (Equiv.swap 3 5 * 1))))⟩

def degreeTwelveModelAFrontierState036 : InvolutionFrontierState 12 :=
  ⟨5, [], (Equiv.swap 8 11 * (Equiv.swap 6 7 * (Equiv.swap 4 9 * (Equiv.swap 3 5 * 1))))⟩

def degreeTwelveModelAFrontierState037 : InvolutionFrontierState 12 :=
  ⟨5, [], (Equiv.swap 7 10 * (Equiv.swap 6 8 * (Equiv.swap 4 9 * (Equiv.swap 3 5 * 1))))⟩

def degreeTwelveModelAFrontierState038 : InvolutionFrontierState 12 :=
  ⟨5, [], (Equiv.swap 7 11 * (Equiv.swap 6 8 * (Equiv.swap 4 9 * (Equiv.swap 3 5 * 1))))⟩

def degreeTwelveModelAFrontierState039 : InvolutionFrontierState 12 :=
  ⟨5, [], (Equiv.swap 7 8 * (Equiv.swap 6 10 * (Equiv.swap 4 9 * (Equiv.swap 3 5 * 1))))⟩

def degreeTwelveModelAFrontierState040 : InvolutionFrontierState 12 :=
  ⟨5, [], (Equiv.swap 7 8 * (Equiv.swap 6 11 * (Equiv.swap 4 9 * (Equiv.swap 3 5 * 1))))⟩

def degreeTwelveModelAFrontierState041 : InvolutionFrontierState 12 :=
  ⟨3, [], (Equiv.swap 4 10 * (Equiv.swap 3 5 * 1))⟩

def degreeTwelveModelAFrontierState042 : InvolutionFrontierState 12 :=
  ⟨5, [], (Equiv.swap 8 9 * (Equiv.swap 6 7 * (Equiv.swap 4 10 * (Equiv.swap 3 5 * 1))))⟩

def degreeTwelveModelAFrontierState043 : InvolutionFrontierState 12 :=
  ⟨5, [], (Equiv.swap 8 11 * (Equiv.swap 6 7 * (Equiv.swap 4 10 * (Equiv.swap 3 5 * 1))))⟩

def degreeTwelveModelAFrontierState044 : InvolutionFrontierState 12 :=
  ⟨5, [], (Equiv.swap 7 9 * (Equiv.swap 6 8 * (Equiv.swap 4 10 * (Equiv.swap 3 5 * 1))))⟩

def degreeTwelveModelAFrontierState045 : InvolutionFrontierState 12 :=
  ⟨5, [], (Equiv.swap 7 11 * (Equiv.swap 6 8 * (Equiv.swap 4 10 * (Equiv.swap 3 5 * 1))))⟩

def degreeTwelveModelAFrontierState046 : InvolutionFrontierState 12 :=
  ⟨5, [], (Equiv.swap 7 8 * (Equiv.swap 6 9 * (Equiv.swap 4 10 * (Equiv.swap 3 5 * 1))))⟩

def degreeTwelveModelAFrontierState047 : InvolutionFrontierState 12 :=
  ⟨5, [], (Equiv.swap 7 8 * (Equiv.swap 6 11 * (Equiv.swap 4 10 * (Equiv.swap 3 5 * 1))))⟩

def degreeTwelveModelAFrontierState048 : InvolutionFrontierState 12 :=
  ⟨3, [], (Equiv.swap 4 11 * (Equiv.swap 3 5 * 1))⟩

def degreeTwelveModelAFrontierState049 : InvolutionFrontierState 12 :=
  ⟨5, [], (Equiv.swap 8 9 * (Equiv.swap 6 7 * (Equiv.swap 4 11 * (Equiv.swap 3 5 * 1))))⟩

def degreeTwelveModelAFrontierState050 : InvolutionFrontierState 12 :=
  ⟨5, [], (Equiv.swap 8 10 * (Equiv.swap 6 7 * (Equiv.swap 4 11 * (Equiv.swap 3 5 * 1))))⟩

def degreeTwelveModelAFrontierState051 : InvolutionFrontierState 12 :=
  ⟨5, [], (Equiv.swap 7 9 * (Equiv.swap 6 8 * (Equiv.swap 4 11 * (Equiv.swap 3 5 * 1))))⟩

def degreeTwelveModelAFrontierState052 : InvolutionFrontierState 12 :=
  ⟨5, [], (Equiv.swap 7 10 * (Equiv.swap 6 8 * (Equiv.swap 4 11 * (Equiv.swap 3 5 * 1))))⟩

def degreeTwelveModelAFrontierState053 : InvolutionFrontierState 12 :=
  ⟨5, [], (Equiv.swap 7 8 * (Equiv.swap 6 9 * (Equiv.swap 4 11 * (Equiv.swap 3 5 * 1))))⟩

def degreeTwelveModelAFrontierState054 : InvolutionFrontierState 12 :=
  ⟨5, [], (Equiv.swap 7 8 * (Equiv.swap 6 10 * (Equiv.swap 4 11 * (Equiv.swap 3 5 * 1))))⟩

def degreeTwelveModelAFrontierState055 : InvolutionFrontierState 12 :=
  ⟨3, [], (Equiv.swap 5 8 * (Equiv.swap 3 6 * 1))⟩

def degreeTwelveModelAFrontierState056 : InvolutionFrontierState 12 :=
  ⟨3, [], (Equiv.swap 4 7 * (Equiv.swap 3 6 * 1))⟩

def degreeTwelveModelAFrontierState057 : InvolutionFrontierState 12 :=
  ⟨3, [], (Equiv.swap 5 6 * (Equiv.swap 3 7 * 1))⟩

def degreeTwelveModelAFrontierState058 : InvolutionFrontierState 12 :=
  ⟨3, [], (Equiv.swap 4 8 * (Equiv.swap 3 7 * 1))⟩

def degreeTwelveModelAFrontierState059 : InvolutionFrontierState 12 :=
  ⟨3, [], (Equiv.swap 5 7 * (Equiv.swap 3 8 * 1))⟩

def degreeTwelveModelAFrontierState060 : InvolutionFrontierState 12 :=
  ⟨3, [], (Equiv.swap 4 6 * (Equiv.swap 3 8 * 1))⟩

def degreeTwelveModelAFrontierState061 : InvolutionFrontierState 12 :=
  ⟨3, [], (Equiv.swap 4 5 * (Equiv.swap 3 9 * 1))⟩

def degreeTwelveModelAFrontierState062 : InvolutionFrontierState 12 :=
  ⟨5, [], (Equiv.swap 8 10 * (Equiv.swap 6 7 * (Equiv.swap 4 5 * (Equiv.swap 3 9 * 1))))⟩

def degreeTwelveModelAFrontierState063 : InvolutionFrontierState 12 :=
  ⟨5, [], (Equiv.swap 8 11 * (Equiv.swap 6 7 * (Equiv.swap 4 5 * (Equiv.swap 3 9 * 1))))⟩

end

end Submission.Section7LowIndexSearch
