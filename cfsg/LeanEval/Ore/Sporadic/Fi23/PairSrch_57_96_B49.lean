module

public import LeanEval.Ore.Sporadic.Fi23.BigAsm
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_3136
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_3137
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_3138
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_3139
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_3140
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_3141
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_3142
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_3143
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_3144
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_3145
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_3146
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_3147
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_3148
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_3149
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_3150
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_3151
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_3152
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_3153
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_3154
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_3155
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_3156
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_3157
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_3158
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_3159
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_3160
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_3161
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_3162
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_3163
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_3164
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_3165
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_3166
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_3167
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_3168

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi23S.Asm

open Wit CFSG.LeanEval.Ore.CertKitBig

theorem blk_57_96_49 : ∀ c, 3136 ≤ c → c < 3169 →
    ((((cfgP ⟨57, by decide⟩ ⟨96, by decide⟩).Ts 0 []).drop (10 * c)).take 10).all
    (fun t => (cfgP ⟨57, by decide⟩ ⟨96, by decide⟩).subT 5 0 [] t == 0) = true := by
  intro c h1 h2
  interval_cases c
  · exact sc_57_96_3136
  · exact sc_57_96_3137
  · exact sc_57_96_3138
  · exact sc_57_96_3139
  · exact sc_57_96_3140
  · exact sc_57_96_3141
  · exact sc_57_96_3142
  · exact sc_57_96_3143
  · exact sc_57_96_3144
  · exact sc_57_96_3145
  · exact sc_57_96_3146
  · exact sc_57_96_3147
  · exact sc_57_96_3148
  · exact sc_57_96_3149
  · exact sc_57_96_3150
  · exact sc_57_96_3151
  · exact sc_57_96_3152
  · exact sc_57_96_3153
  · exact sc_57_96_3154
  · exact sc_57_96_3155
  · exact sc_57_96_3156
  · exact sc_57_96_3157
  · exact sc_57_96_3158
  · exact sc_57_96_3159
  · exact sc_57_96_3160
  · exact sc_57_96_3161
  · exact sc_57_96_3162
  · exact sc_57_96_3163
  · exact sc_57_96_3164
  · exact sc_57_96_3165
  · exact sc_57_96_3166
  · exact sc_57_96_3167
  · exact sc_57_96_3168

end CFSG.LeanEval.Ore.Fi23S.Asm
