module

public import LeanEval.Ore.Sporadic.HNW.Bridge
public import LeanEval.Ore.Sporadic.HNW.WitA
public import LeanEval.Ore.Sporadic.HNW.WitG_5b
public import LeanEval.Ore.Sporadic.HNW.WitG_19a
public import LeanEval.Ore.Sporadic.HNW.WitG_19b
public import LeanEval.Ore.Sporadic.HNW.WitG_25a
public import LeanEval.Ore.Sporadic.HNW.WitG_25b
public import LeanEval.Ore.Sporadic.HNW.WitG_8a
public import LeanEval.Ore.Sporadic.HNW.WitG_10a
public import LeanEval.Ore.Sporadic.HNW.WitG_22a
public import LeanEval.Ore.Sporadic.HNW.WitG_40a
public import LeanEval.Ore.Sporadic.HNW.WitG_40b
public import LeanEval.Ore.Sporadic.HNW.WitG_5c
public import LeanEval.Ore.Sporadic.HNW.WitG_5d
public import LeanEval.Ore.Sporadic.HNW.WitG_15b
public import LeanEval.Ore.Sporadic.HNW.WitG_15c
public import LeanEval.Ore.Sporadic.HNCls.Data

/-!
# HN: the commutator witnesses for the 27 classes with no fixed point, in the permutation model

`hnw_comm_all i` (for `fixTabC i = 0`): the representative `wordPerm (repW i)` of class `i` is the
image of a commutator of `PH`.  (`wordPH (repW i) ∈ commutatorSet PH` is the `Subtype.ext` of this.)
-/

public section

namespace CFSG.LeanEval.Ore.HNW

open CFSG.Sporadic.HNSchreier CFSG.LeanEval.Ore CFSG.LeanEval.Ore.HNCls Ore.HNFix

set_option maxRecDepth 100000 in
theorem hnw_comm_all (i : Fin 54) (h : fixTabC i = 0) :
    ∃ g ∈ commutatorSet PH, (g : Equiv.Perm X) = wordPerm (repW i) := by
  fin_cases i
  · exact absurd h (by decide +kernel) -- 1a
  · exact absurd h (by decide +kernel) -- 2a
  · exact absurd h (by decide +kernel) -- 2b
  · exact absurd h (by decide +kernel) -- 3a
  · exact absurd h (by decide +kernel) -- 3b
  · exact absurd h (by decide +kernel) -- 4a
  · exact absurd h (by decide +kernel) -- 4b
  · -- 4c
    have e : (repW 7).map cv = [-2, 1, 2, 1, 2, 1, -2, 1, 2, 1, 2, 1, -2, 1, 2, 1, 2, 1, -2, 1, 2, 1, 2, 1, -2, 1, 2, 1, 2, 1] := by decide +kernel
    have hh := e ▸ hnwA_4c
    exact comm_bridge _ (by decide +kernel) hh
  · exact absurd h (by decide +kernel) -- 5a
  · -- 5b
    have e : (repW 9).map cv = [-2, 1, 2, 1, -2, 1, -2, 1, -2, 1, 2, 1, -2, 1, -2, 1, 2, 1, -2, 1, 2, 1, -2, 1, -2, 1, -2, 1, 2, 1, -2, 1, -2, 1, 2, 1, 2, 1] := by decide +kernel
    have hh := e ▸ hnwG_5b
    exact comm_bridge _ (by decide +kernel) hh
  · -- 5c
    have e : (repW 10).map cv = [-2, 1, 2, 1, 2, 1, -2, 1, 2, 1, 2, 1, -2, 1, 2, 1, 2, 1, -2, 1, 2, 1, 2, 1] := by decide +kernel
    have hh := e ▸ hnwG_5c
    exact comm_bridge _ (by decide +kernel) hh
  · -- 5d
    have e : (repW 11).map cv = [-2, 1, 2, 1, 2, 1, -2, 1, 2, 1, 2, 1, -2, 1, 2, 1, 2, 1, -2, 1, 2, 1, 2, 1, -2, 1, 2, 1, 2, 1, -2, 1, 2, 1, 2, 1, -2, 1, 2, 1, 2, 1, -2, 1, 2, 1, 2, 1] := by decide +kernel
    have hh := e ▸ hnwG_5d
    exact comm_bridge _ (by decide +kernel) hh
  · exact absurd h (by decide +kernel) -- 5e
  · exact absurd h (by decide +kernel) -- 6a
  · exact absurd h (by decide +kernel) -- 6b
  · exact absurd h (by decide +kernel) -- 6c
  · exact absurd h (by decide +kernel) -- 7a
  · -- 8a
    have e : (repW 17).map cv = [-2, 1, -2, 1, -2, 1, -2, 1, -2, 1, 2, 1, -2, 1, 2, 1, 2, 1, -2, 1, 2, 1, 2, 1, -2, 1, 2, 1, 2, 1] := by decide +kernel
    have hh := e ▸ hnwG_8a
    exact comm_bridge _ (by decide +kernel) hh
  · exact absurd h (by decide +kernel) -- 8b
  · exact absurd h (by decide +kernel) -- 9a
  · -- 10a
    have e : (repW 20).map cv = [-2, 1, -2, 1, -2, 1, 2, 1, 2, 1, -2, 1, -2, 1, 2, 1, -2, 1, -2, 1, -2, 1, 2, 1, -2, 1, -2, 1, 2, 1, 2, 1, -2, 1, 2, 1, 2, 1] := by decide +kernel
    have hh := e ▸ hnwG_10a
    exact comm_bridge _ (by decide +kernel) hh
  · exact absurd h (by decide +kernel) -- 10b
  · -- 10c
    have e : (repW 22).map cv = [-2, 1, -2, 1, -2, 1, -2, 1, -2, 1, 2, 1, -2, 1, -2, 1, -2, 1, -2, 1, -2, 1, 2, 1] := by decide +kernel
    have hh := e ▸ hnwA_10c
    exact comm_bridge _ (by decide +kernel) hh
  · -- 10d
    have e : (repW 23).map cv = [-2, 1, 2, 1, 2, 1, -2, 1, 2, 1, 2, 1] := by decide +kernel
    have hh := e ▸ hnwA_10d
    exact comm_bridge _ (by decide +kernel) hh
  · -- 10e
    have e : (repW 24).map cv = [-2, 1, 2, 1, 2, 1, -2, 1, 2, 1, 2, 1, -2, 1, 2, 1, 2, 1, -2, 1, 2, 1, 2, 1, -2, 1, 2, 1, 2, 1, -2, 1, 2, 1, 2, 1] := by decide +kernel
    have hh := e ▸ hnwA_10e
    exact comm_bridge _ (by decide +kernel) hh
  · exact absurd h (by decide +kernel) -- 10f
  · -- 10g
    have e : (repW 26).map cv = [-2, 1, -2, 1, -2, 1, -2, 1, -2, 1, -2, 1, -2, 1, 2, 1, -2, 1, -2, 1, -2, 1, 2, 1] := by decide +kernel
    have hh := e ▸ hnwA_10g
    exact comm_bridge _ (by decide +kernel) hh
  · -- 10h
    have e : (repW 27).map cv = [-2, 1, -2, 1, -2, 1, -2, 1, -2, 1, -2, 1, -2, 1, 2, 1, -2, 1, -2, 1, -2, 1, 2, 1, -2, 1, -2, 1, -2, 1, -2, 1, -2, 1, -2, 1, -2, 1, 2, 1, -2, 1, -2, 1, -2, 1, 2, 1, -2, 1, -2, 1, -2, 1, -2, 1, -2, 1, -2, 1, -2, 1, 2, 1, -2, 1, -2, 1, -2, 1, 2, 1] := by decide +kernel
    have hh := e ▸ hnwA_10h
    exact comm_bridge _ (by decide +kernel) hh
  · exact absurd h (by decide +kernel) -- 11a
  · exact absurd h (by decide +kernel) -- 12a
  · exact absurd h (by decide +kernel) -- 12b
  · -- 12c
    have e : (repW 31).map cv = [-2, 1, -2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1] := by decide +kernel
    have hh := e ▸ hnwA_12c
    exact comm_bridge _ (by decide +kernel) hh
  · exact absurd h (by decide +kernel) -- 14a
  · exact absurd h (by decide +kernel) -- 15a
  · -- 15b
    have e : (repW 34).map cv = [-2, 1, -2, 1, 2, 1, 2, 1, 2, 1, 2, 1] := by decide +kernel
    have hh := e ▸ hnwG_15b
    exact comm_bridge _ (by decide +kernel) hh
  · -- 15c
    have e : (repW 35).map cv = [-2, 1, -2, 1, 2, 1, 2, 1, 2, 1, 2, 1, -2, 1, -2, 1, 2, 1, 2, 1, 2, 1, 2, 1] := by decide +kernel
    have hh := e ▸ hnwG_15c
    exact comm_bridge _ (by decide +kernel) hh
  · -- 19a
    have e : (repW 36).map cv = [-2, 1, -2, 1, -2, 1, -2, 1, 2, 1, -2, 1, -2, 1, -2, 1, 2, 1, -2, 1, -2, 1, 2, 1, -2, 1, -2, 1, 2, 1] := by decide +kernel
    have hh := e ▸ hnwG_19a
    exact comm_bridge _ (by decide +kernel) hh
  · -- 19b
    have e : (repW 37).map cv = [-2, 1, -2, 1, -2, 1, -2, 1, 2, 1, -2, 1, -2, 1, -2, 1, 2, 1, -2, 1, -2, 1, 2, 1, -2, 1, -2, 1, 2, 1, -2, 1, -2, 1, -2, 1, -2, 1, 2, 1, -2, 1, -2, 1, -2, 1, 2, 1, -2, 1, -2, 1, 2, 1, -2, 1, -2, 1, 2, 1] := by decide +kernel
    have hh := e ▸ hnwG_19b
    exact comm_bridge _ (by decide +kernel) hh
  · -- 20a
    have e : (repW 38).map cv = [-2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1] := by decide +kernel
    have hh := e ▸ hnwA_20a
    exact comm_bridge _ (by decide +kernel) hh
  · -- 20b
    have e : (repW 39).map cv = [-2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1, -2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1, -2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1] := by decide +kernel
    have hh := e ▸ hnwA_20b
    exact comm_bridge _ (by decide +kernel) hh
  · exact absurd h (by decide +kernel) -- 20c
  · -- 20d
    have e : (repW 41).map cv = [-2, 1, 2, 1, 2, 1] := by decide +kernel
    have hh := e ▸ hnwA_20d
    exact comm_bridge _ (by decide +kernel) hh
  · -- 20e
    have e : (repW 42).map cv = [-2, 1, 2, 1, 2, 1, -2, 1, 2, 1, 2, 1, -2, 1, 2, 1, 2, 1] := by decide +kernel
    have hh := e ▸ hnwA_20e
    exact comm_bridge _ (by decide +kernel) hh
  · exact absurd h (by decide +kernel) -- 21a
  · -- 22a
    have e : (repW 44).map cv = [2, 1] := by decide +kernel
    have hh := e ▸ hnwG_22a
    exact comm_bridge _ (by decide +kernel) hh
  · -- 25a
    have e : (repW 45).map cv = [-2, 1, 2, 1, 2, 1, 2, 1, 2, 1] := by decide +kernel
    have hh := e ▸ hnwG_25a
    exact comm_bridge _ (by decide +kernel) hh
  · -- 25b
    have e : (repW 46).map cv = [-2, 1, 2, 1, 2, 1, 2, 1, 2, 1, -2, 1, 2, 1, 2, 1, 2, 1, 2, 1] := by decide +kernel
    have hh := e ▸ hnwG_25b
    exact comm_bridge _ (by decide +kernel) hh
  · exact absurd h (by decide +kernel) -- 30a
  · -- 30b
    have e : (repW 48).map cv = [-2, 1, -2, 1, 2, 1, -2, 1, -2, 1, 2, 1, 2, 1, -2, 1, -2, 1, 2, 1, 2, 1, -2, 1, -2, 1, 2, 1, 2, 1] := by decide +kernel
    have hh := e ▸ hnwA_30b
    exact comm_bridge _ (by decide +kernel) hh
  · -- 30c
    have e : (repW 49).map cv = [-2, 1, -2, 1, 2, 1, -2, 1, -2, 1, 2, 1, 2, 1, -2, 1, -2, 1, 2, 1, 2, 1, -2, 1, -2, 1, 2, 1, 2, 1, -2, 1, -2, 1, 2, 1, -2, 1, -2, 1, 2, 1, 2, 1, -2, 1, -2, 1, 2, 1, 2, 1, -2, 1, -2, 1, 2, 1, 2, 1, -2, 1, -2, 1, 2, 1, -2, 1, -2, 1, 2, 1, 2, 1, -2, 1, -2, 1, 2, 1, 2, 1, -2, 1, -2, 1, 2, 1, 2, 1, -2, 1, -2, 1, 2, 1, -2, 1, -2, 1, 2, 1, 2, 1, -2, 1, -2, 1, 2, 1, 2, 1, -2, 1, -2, 1, 2, 1, 2, 1, -2, 1, -2, 1, 2, 1, -2, 1, -2, 1, 2, 1, 2, 1, -2, 1, -2, 1, 2, 1, 2, 1, -2, 1, -2, 1, 2, 1, 2, 1, -2, 1, -2, 1, 2, 1, -2, 1, -2, 1, 2, 1, 2, 1, -2, 1, -2, 1, 2, 1, 2, 1, -2, 1, -2, 1, 2, 1, 2, 1, -2, 1, -2, 1, 2, 1, -2, 1, -2, 1, 2, 1, 2, 1, -2, 1, -2, 1, 2, 1, 2, 1, -2, 1, -2, 1, 2, 1, 2, 1] := by decide +kernel
    have hh := e ▸ hnwA_30c
    exact comm_bridge _ (by decide +kernel) hh
  · exact absurd h (by decide +kernel) -- 35a
  · exact absurd h (by decide +kernel) -- 35b
  · -- 40a
    have e : (repW 52).map cv = [-2, 1, -2, 1, -2, 1, -2, 1, 2, 1, -2, 1, -2, 1, -2, 1, 2, 1, -2, 1, -2, 1, 2, 1] := by decide +kernel
    have hh := e ▸ hnwG_40a
    exact comm_bridge _ (by decide +kernel) hh
  · -- 40b
    have e : (repW 53).map cv = [-2, 1, -2, 1, -2, 1, -2, 1, 2, 1, -2, 1, -2, 1, -2, 1, 2, 1, -2, 1, -2, 1, 2, 1, -2, 1, -2, 1, -2, 1, -2, 1, 2, 1, -2, 1, -2, 1, -2, 1, 2, 1, -2, 1, -2, 1, 2, 1, -2, 1, -2, 1, -2, 1, -2, 1, 2, 1, -2, 1, -2, 1, -2, 1, 2, 1, -2, 1, -2, 1, 2, 1] := by decide +kernel
    have hh := e ▸ hnwG_40b
    exact comm_bridge _ (by decide +kernel) hh

end CFSG.LeanEval.Ore.HNW
