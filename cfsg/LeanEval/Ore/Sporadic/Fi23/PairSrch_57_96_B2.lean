module

public import LeanEval.Ore.Sporadic.Fi23.BigAsm
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_128
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_129
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_130
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_131
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_132
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_133
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_134
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_135
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_136
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_137
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_138
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_139
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_140
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_141
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_142
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_143
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_144
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_145
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_146
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_147
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_148
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_149
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_150
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_151
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_152
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_153
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_154
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_155
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_156
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_157
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_158
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_159
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_160
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_161
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_162
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_163
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_164
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_165
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_166
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_167
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_168
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_169
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_170
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_171
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_172
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_173
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_174
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_175
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_176
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_177
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_178
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_179
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_180
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_181
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_182
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_183
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_184
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_185
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_186
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_187
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_188
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_189
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_190
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_191

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi23S.Asm

open Wit CFSG.LeanEval.Ore.CertKitBig

theorem blk_57_96_2 : ∀ c, 128 ≤ c → c < 192 →
    ((((cfgP ⟨57, by decide⟩ ⟨96, by decide⟩).Ts 0 []).drop (10 * c)).take 10).all
    (fun t => (cfgP ⟨57, by decide⟩ ⟨96, by decide⟩).subT 5 0 [] t == 0) = true := by
  intro c h1 h2
  interval_cases c
  · exact sc_57_96_128
  · exact sc_57_96_129
  · exact sc_57_96_130
  · exact sc_57_96_131
  · exact sc_57_96_132
  · exact sc_57_96_133
  · exact sc_57_96_134
  · exact sc_57_96_135
  · exact sc_57_96_136
  · exact sc_57_96_137
  · exact sc_57_96_138
  · exact sc_57_96_139
  · exact sc_57_96_140
  · exact sc_57_96_141
  · exact sc_57_96_142
  · exact sc_57_96_143
  · exact sc_57_96_144
  · exact sc_57_96_145
  · exact sc_57_96_146
  · exact sc_57_96_147
  · exact sc_57_96_148
  · exact sc_57_96_149
  · exact sc_57_96_150
  · exact sc_57_96_151
  · exact sc_57_96_152
  · exact sc_57_96_153
  · exact sc_57_96_154
  · exact sc_57_96_155
  · exact sc_57_96_156
  · exact sc_57_96_157
  · exact sc_57_96_158
  · exact sc_57_96_159
  · exact sc_57_96_160
  · exact sc_57_96_161
  · exact sc_57_96_162
  · exact sc_57_96_163
  · exact sc_57_96_164
  · exact sc_57_96_165
  · exact sc_57_96_166
  · exact sc_57_96_167
  · exact sc_57_96_168
  · exact sc_57_96_169
  · exact sc_57_96_170
  · exact sc_57_96_171
  · exact sc_57_96_172
  · exact sc_57_96_173
  · exact sc_57_96_174
  · exact sc_57_96_175
  · exact sc_57_96_176
  · exact sc_57_96_177
  · exact sc_57_96_178
  · exact sc_57_96_179
  · exact sc_57_96_180
  · exact sc_57_96_181
  · exact sc_57_96_182
  · exact sc_57_96_183
  · exact sc_57_96_184
  · exact sc_57_96_185
  · exact sc_57_96_186
  · exact sc_57_96_187
  · exact sc_57_96_188
  · exact sc_57_96_189
  · exact sc_57_96_190
  · exact sc_57_96_191

end CFSG.LeanEval.Ore.Fi23S.Asm
