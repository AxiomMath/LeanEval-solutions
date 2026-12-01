module

public import LeanEval.Ore.Sporadic.Fi23.BigAsm
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_128
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_129
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_130
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_131
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_132
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_133
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_134
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_135
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_136
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_137
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_138
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_139
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_140
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_141
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_142
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_143
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_144
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_145
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_146
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_147
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_148
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_149
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_150
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_151
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_152
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_153
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_154
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_155
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_156
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_157
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_158
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_159
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_160
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_161
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_162
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_163
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_164
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_165
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_166
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_167
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_168
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_169
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_170
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_171
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_172
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_173
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_174
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_175
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_176
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_177
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_178
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_179
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_180
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_181
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_182
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_183
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_184
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_185
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_186
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_187
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_188
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_189
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_190
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_191

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi23S.Asm

open Wit CFSG.LeanEval.Ore.CertKitBig

theorem blk_35_93_2 : ∀ c, 128 ≤ c → c < 192 →
    ((((cfgP ⟨35, by decide⟩ ⟨93, by decide⟩).Ts 0 []).drop (10 * c)).take 10).all
    (fun t => (cfgP ⟨35, by decide⟩ ⟨93, by decide⟩).subT 5 0 [] t == 0) = true := by
  intro c h1 h2
  interval_cases c
  · exact sc_35_93_128
  · exact sc_35_93_129
  · exact sc_35_93_130
  · exact sc_35_93_131
  · exact sc_35_93_132
  · exact sc_35_93_133
  · exact sc_35_93_134
  · exact sc_35_93_135
  · exact sc_35_93_136
  · exact sc_35_93_137
  · exact sc_35_93_138
  · exact sc_35_93_139
  · exact sc_35_93_140
  · exact sc_35_93_141
  · exact sc_35_93_142
  · exact sc_35_93_143
  · exact sc_35_93_144
  · exact sc_35_93_145
  · exact sc_35_93_146
  · exact sc_35_93_147
  · exact sc_35_93_148
  · exact sc_35_93_149
  · exact sc_35_93_150
  · exact sc_35_93_151
  · exact sc_35_93_152
  · exact sc_35_93_153
  · exact sc_35_93_154
  · exact sc_35_93_155
  · exact sc_35_93_156
  · exact sc_35_93_157
  · exact sc_35_93_158
  · exact sc_35_93_159
  · exact sc_35_93_160
  · exact sc_35_93_161
  · exact sc_35_93_162
  · exact sc_35_93_163
  · exact sc_35_93_164
  · exact sc_35_93_165
  · exact sc_35_93_166
  · exact sc_35_93_167
  · exact sc_35_93_168
  · exact sc_35_93_169
  · exact sc_35_93_170
  · exact sc_35_93_171
  · exact sc_35_93_172
  · exact sc_35_93_173
  · exact sc_35_93_174
  · exact sc_35_93_175
  · exact sc_35_93_176
  · exact sc_35_93_177
  · exact sc_35_93_178
  · exact sc_35_93_179
  · exact sc_35_93_180
  · exact sc_35_93_181
  · exact sc_35_93_182
  · exact sc_35_93_183
  · exact sc_35_93_184
  · exact sc_35_93_185
  · exact sc_35_93_186
  · exact sc_35_93_187
  · exact sc_35_93_188
  · exact sc_35_93_189
  · exact sc_35_93_190
  · exact sc_35_93_191

end CFSG.LeanEval.Ore.Fi23S.Asm
