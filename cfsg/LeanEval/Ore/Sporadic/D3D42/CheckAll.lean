module

public import Mathlib.Tactic.IntervalCases
public import LeanEval.Ore.Sporadic.D3D42.Data
public import LeanEval.Ore.Sporadic.D3D42.CheckC0
public import LeanEval.Ore.Sporadic.D3D42.CheckC1
public import LeanEval.Ore.Sporadic.D3D42.CheckC2
public import LeanEval.Ore.Sporadic.D3D42.CheckC3
public import LeanEval.Ore.Sporadic.D3D42.CheckC4
public import LeanEval.Ore.Sporadic.D3D42.CheckC5
public import LeanEval.Ore.Sporadic.D3D42.CheckC6
public import LeanEval.Ore.Sporadic.D3D42.CheckC8
public import LeanEval.Ore.Sporadic.D3D42.CheckC9
public import LeanEval.Ore.Sporadic.D3D42.CheckC10
public import LeanEval.Ore.Sporadic.D3D42.CheckC11
public import LeanEval.Ore.Sporadic.D3D42.CheckC12
public import LeanEval.Ore.Sporadic.D3D42.CheckC13
public import LeanEval.Ore.Sporadic.D3D42.CheckC14
public import LeanEval.Ore.Sporadic.D3D42.CheckC15
public import LeanEval.Ore.Sporadic.D3D42.CheckC16
public import LeanEval.Ore.Sporadic.D3D42.CheckC17
public import LeanEval.Ore.Sporadic.D3D42.CheckC18
public import LeanEval.Ore.Sporadic.D3D42.CheckC19
public import LeanEval.Ore.Sporadic.D3D42.CheckC20
public import LeanEval.Ore.Sporadic.D3D42.CheckC21
public import LeanEval.Ore.Sporadic.D3D42.CheckC22
public import LeanEval.Ore.Sporadic.D3D42.CheckC23
public import LeanEval.Ore.Sporadic.D3D42.CheckC24
public import LeanEval.Ore.Sporadic.D3D42.CheckC25
public import LeanEval.Ore.Sporadic.D3D42.CheckC26
public import LeanEval.Ore.Sporadic.D3D42.CheckC27
public import LeanEval.Ore.Sporadic.D3D42.CheckC28
public import LeanEval.Ore.Sporadic.D3D42.CheckC29
public import LeanEval.Ore.Sporadic.D3D42.CheckC30
public import LeanEval.Ore.Sporadic.D3D42.CheckC31
public import LeanEval.Ore.Sporadic.D3D42.CheckC32
public import LeanEval.Ore.Sporadic.D3D42.CheckC33
public import LeanEval.Ore.Sporadic.D3D42.Class7All
public import LeanEval.Ore.Sporadic.D3D42.LabAll
public import LeanEval.Ore.Sporadic.D3D42.CheckB_TsOK_true
public import LeanEval.Ore.Sporadic.D3D42.CheckB_coverOK_true
public import LeanEval.Ore.Sporadic.D3D42.CheckB_fxOK_true
public import LeanEval.Ore.Sporadic.D3D42.CheckB_decompOK_true
public import LeanEval.Ore.Sporadic.D3D42.CheckB_repOK_all
public import LeanEval.Ore.Sporadic.D3D42.CheckB_sumOK_true
public import LeanEval.Ore.Sporadic.D3D42.CheckP0
public import LeanEval.Ore.Sporadic.D3D42.CheckP1
public import LeanEval.Ore.Sporadic.D3D42.CheckP2
public import LeanEval.Ore.Sporadic.D3D42.CheckP3
public import LeanEval.Ore.Sporadic.D3D42.CheckP4
public import LeanEval.Ore.Sporadic.D3D42.CheckP5
public import LeanEval.Ore.Sporadic.D3D42.CheckP6
public import LeanEval.Ore.Sporadic.D3D42.CheckP7
public import LeanEval.Ore.Sporadic.D3D42.CheckP8
public import LeanEval.Ore.Sporadic.D3D42.CheckP9
public import LeanEval.Ore.Sporadic.D3D42.CheckP10
public import LeanEval.Ore.Sporadic.D3D42.CheckP11
public import LeanEval.Ore.Sporadic.D3D42.CheckP12
public import LeanEval.Ore.Sporadic.D3D42.CheckP13
public import LeanEval.Ore.Sporadic.D3D42.CheckP14
public import LeanEval.Ore.Sporadic.D3D42.CheckP15
public import LeanEval.Ore.Sporadic.D3D42.CheckP16
public import LeanEval.Ore.Sporadic.D3D42.CheckP17
public import LeanEval.Ore.Sporadic.D3D42.CheckP18
public import LeanEval.Ore.Sporadic.D3D42.CheckP19
public import LeanEval.Ore.Sporadic.D3D42.CheckP20
public import LeanEval.Ore.Sporadic.D3D42.Pair21All
public import LeanEval.Ore.Sporadic.D3D42.Pair22All
public import LeanEval.Ore.Sporadic.D3D42.CheckP23
public import LeanEval.Ore.Sporadic.D3D42.CheckP24
public import LeanEval.Ore.Sporadic.D3D42.CheckP25
public import LeanEval.Ore.Sporadic.D3D42.CheckP26
public import LeanEval.Ore.Sporadic.D3D42.CheckP27
public import LeanEval.Ore.Sporadic.D3D42.CheckP28
public import LeanEval.Ore.Sporadic.D3D42.CheckP29
public import LeanEval.Ore.Sporadic.D3D42.CheckP30
public import LeanEval.Ore.Sporadic.D3D42.CheckP31
public import LeanEval.Ore.Sporadic.D3D42.CheckP32

public section

namespace CFSG.LeanEval.Ore.CertKit.D3D42

theorem classOK_all : ∀ k < data.K, data.classOK k = true := by
  intro k hk
  have hK : data.K = 34 := rfl
  rw [hK] at hk
  interval_cases k
  · exact classOK_0
  · exact classOK_1
  · exact classOK_2
  · exact classOK_3
  · exact classOK_4
  · exact classOK_5
  · exact classOK_6
  · exact classOK_7
  · exact classOK_8
  · exact classOK_9
  · exact classOK_10
  · exact classOK_11
  · exact classOK_12
  · exact classOK_13
  · exact classOK_14
  · exact classOK_15
  · exact classOK_16
  · exact classOK_17
  · exact classOK_18
  · exact classOK_19
  · exact classOK_20
  · exact classOK_21
  · exact classOK_22
  · exact classOK_23
  · exact classOK_24
  · exact classOK_25
  · exact classOK_26
  · exact classOK_27
  · exact classOK_28
  · exact classOK_29
  · exact classOK_30
  · exact classOK_31
  · exact classOK_32
  · exact classOK_33

theorem row_of {j : ℕ} (h : (List.range data.K).all (fun k => !decide (j < k) || data.pairOK j k) = true)
    {k : ℕ} (hk : k < data.K) (hjk : j < k) : data.pairOK j k = true := by
  have := (List.all_eq_true.1 h) k (List.mem_range.2 hk)
  simpa [hjk] using this

theorem pairOK_all : ∀ j k, j < data.K → k < data.K → j < k → data.pairOK j k = true := by
  intro j k hj hk hjk
  have hK : data.K = 34 := rfl
  have hj' : j < 33 := by omega
  interval_cases j
  · exact row_of pairRow_0 hk hjk
  · exact row_of pairRow_1 hk hjk
  · exact row_of pairRow_2 hk hjk
  · exact row_of pairRow_3 hk hjk
  · exact row_of pairRow_4 hk hjk
  · exact row_of pairRow_5 hk hjk
  · exact row_of pairRow_6 hk hjk
  · exact row_of pairRow_7 hk hjk
  · exact row_of pairRow_8 hk hjk
  · exact row_of pairRow_9 hk hjk
  · exact row_of pairRow_10 hk hjk
  · exact row_of pairRow_11 hk hjk
  · exact row_of pairRow_12 hk hjk
  · exact row_of pairRow_13 hk hjk
  · exact row_of pairRow_14 hk hjk
  · exact row_of pairRow_15 hk hjk
  · exact row_of pairRow_16 hk hjk
  · exact row_of pairRow_17 hk hjk
  · exact row_of pairRow_18 hk hjk
  · exact row_of pairRow_19 hk hjk
  · exact row_of pairRow_20 hk hjk
  · exact row_of pairRow_21 hk hjk
  · exact row_of pairRow_22 hk hjk
  · exact row_of pairRow_23 hk hjk
  · exact row_of pairRow_24 hk hjk
  · exact row_of pairRow_25 hk hjk
  · exact row_of pairRow_26 hk hjk
  · exact row_of pairRow_27 hk hjk
  · exact row_of pairRow_28 hk hjk
  · exact row_of pairRow_29 hk hjk
  · exact row_of pairRow_30 hk hjk
  · exact row_of pairRow_31 hk hjk
  · exact row_of pairRow_32 hk hjk

end CFSG.LeanEval.Ore.CertKit.D3D42
