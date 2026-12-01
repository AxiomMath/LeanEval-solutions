module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C7bM.V_0
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C7bM.V_1
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C7bM.V_2
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C7bM.V_3
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C7bM.V_4
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C7bM.V_5
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C7bM.V_6
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C7bM.V_7
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C7bM.V_8
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C7bM.V_9
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C7bM.V_10
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C7bM.V_11
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C7bM.V_12
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C7bM.V_13
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C7bM.V_14
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C7bM.V_15
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C7bM.V_16
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C7bM.V_17
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C7bM.V_18
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C7bM.V_19
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C7bM.V_20
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C7bM.V_21
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C7bM.V_22
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C7bM.V_23
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C7bM.V_24
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C7bM.V_25
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C7bM.V_26
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C7bM.V_27
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C7bM.V_28
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C7bM.V_29
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C7bM.V_30
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C7bM.V_31
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C7bM.V_32
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C7bM.V_33
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C7bM.V_34
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C7bM.V_35
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C7bM.V_36
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C7bM.V_37
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C7bM.V_38
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C7bM.V_39
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C7bM.V_40
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C7bM.V_41
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C7bM.V_42
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C7bM.V_43
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C7bM.V_44
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C7bM.V_45
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C7bM.V_46
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C7bM.V_47
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C7bM.V_48
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C7bM.V_49
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C7bM.V_50
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C7bM.V_51

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C7bM_hv : ∀ v < 306936, C7bM_vP v = true := by
  refine all_of_chunks C7bM_vP 6000 52 306936 (by norm_num) (by norm_num) ?_
  intro j hj
  interval_cases j
  · exact C7bM_v0
  · exact C7bM_v1
  · exact C7bM_v2
  · exact C7bM_v3
  · exact C7bM_v4
  · exact C7bM_v5
  · exact C7bM_v6
  · exact C7bM_v7
  · exact C7bM_v8
  · exact C7bM_v9
  · exact C7bM_v10
  · exact C7bM_v11
  · exact C7bM_v12
  · exact C7bM_v13
  · exact C7bM_v14
  · exact C7bM_v15
  · exact C7bM_v16
  · exact C7bM_v17
  · exact C7bM_v18
  · exact C7bM_v19
  · exact C7bM_v20
  · exact C7bM_v21
  · exact C7bM_v22
  · exact C7bM_v23
  · exact C7bM_v24
  · exact C7bM_v25
  · exact C7bM_v26
  · exact C7bM_v27
  · exact C7bM_v28
  · exact C7bM_v29
  · exact C7bM_v30
  · exact C7bM_v31
  · exact C7bM_v32
  · exact C7bM_v33
  · exact C7bM_v34
  · exact C7bM_v35
  · exact C7bM_v36
  · exact C7bM_v37
  · exact C7bM_v38
  · exact C7bM_v39
  · exact C7bM_v40
  · exact C7bM_v41
  · exact C7bM_v42
  · exact C7bM_v43
  · exact C7bM_v44
  · exact C7bM_v45
  · exact C7bM_v46
  · exact C7bM_v47
  · exact C7bM_v48
  · exact C7bM_v49
  · exact C7bM_v50
  · exact C7bM_v51

end CFSG.LeanEval.Ore.Fi24S
