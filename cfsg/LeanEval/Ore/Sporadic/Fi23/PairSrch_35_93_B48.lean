module

public import LeanEval.Ore.Sporadic.Fi23.BigAsm
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_3072
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_3073
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_3074
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_3075
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_3076
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_3077
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_3078
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_3079
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_3080
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_3081
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_3082
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_3083
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_3084
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_3085
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_3086
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_3087
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_3088
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_3089
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_3090
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_3091
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_3092
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_3093
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_3094
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_3095
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_3096
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_3097
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_3098
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_3099
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_3100
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_3101
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_3102
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_3103
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_3104
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_3105
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_3106
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_3107
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_3108
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_3109
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_3110
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_3111
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_3112
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_3113
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_3114
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_3115
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_3116
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_3117
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_3118
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_3119
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_3120
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_3121
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_3122
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_3123
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_3124
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_3125
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_3126
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_3127
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_3128
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_3129
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_3130
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_3131
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_3132
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_3133
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_3134
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_3135

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi23S.Asm

open Wit CFSG.LeanEval.Ore.CertKitBig

theorem blk_35_93_48 : ∀ c, 3072 ≤ c → c < 3136 →
    ((((cfgP ⟨35, by decide⟩ ⟨93, by decide⟩).Ts 0 []).drop (10 * c)).take 10).all
    (fun t => (cfgP ⟨35, by decide⟩ ⟨93, by decide⟩).subT 5 0 [] t == 0) = true := by
  intro c h1 h2
  interval_cases c
  · exact sc_35_93_3072
  · exact sc_35_93_3073
  · exact sc_35_93_3074
  · exact sc_35_93_3075
  · exact sc_35_93_3076
  · exact sc_35_93_3077
  · exact sc_35_93_3078
  · exact sc_35_93_3079
  · exact sc_35_93_3080
  · exact sc_35_93_3081
  · exact sc_35_93_3082
  · exact sc_35_93_3083
  · exact sc_35_93_3084
  · exact sc_35_93_3085
  · exact sc_35_93_3086
  · exact sc_35_93_3087
  · exact sc_35_93_3088
  · exact sc_35_93_3089
  · exact sc_35_93_3090
  · exact sc_35_93_3091
  · exact sc_35_93_3092
  · exact sc_35_93_3093
  · exact sc_35_93_3094
  · exact sc_35_93_3095
  · exact sc_35_93_3096
  · exact sc_35_93_3097
  · exact sc_35_93_3098
  · exact sc_35_93_3099
  · exact sc_35_93_3100
  · exact sc_35_93_3101
  · exact sc_35_93_3102
  · exact sc_35_93_3103
  · exact sc_35_93_3104
  · exact sc_35_93_3105
  · exact sc_35_93_3106
  · exact sc_35_93_3107
  · exact sc_35_93_3108
  · exact sc_35_93_3109
  · exact sc_35_93_3110
  · exact sc_35_93_3111
  · exact sc_35_93_3112
  · exact sc_35_93_3113
  · exact sc_35_93_3114
  · exact sc_35_93_3115
  · exact sc_35_93_3116
  · exact sc_35_93_3117
  · exact sc_35_93_3118
  · exact sc_35_93_3119
  · exact sc_35_93_3120
  · exact sc_35_93_3121
  · exact sc_35_93_3122
  · exact sc_35_93_3123
  · exact sc_35_93_3124
  · exact sc_35_93_3125
  · exact sc_35_93_3126
  · exact sc_35_93_3127
  · exact sc_35_93_3128
  · exact sc_35_93_3129
  · exact sc_35_93_3130
  · exact sc_35_93_3131
  · exact sc_35_93_3132
  · exact sc_35_93_3133
  · exact sc_35_93_3134
  · exact sc_35_93_3135

end CFSG.LeanEval.Ore.Fi23S.Asm
