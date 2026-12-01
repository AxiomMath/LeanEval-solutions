module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P80_81b.Defs
public import LeanEval.Ore.Sporadic.Fi24Big.ClsSplitK
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P80_81b.N2_185871_231320
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P80_81b.N2_185871_139225
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P80_81b.N2_185871_205788
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P80_81b.N2_185871_235894
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P80_81b.N2_185871_131191
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P80_81b.N2_185871_266135
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P80_81b.N2_185871_139062
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P80_81b.N2_185871_74484
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P80_81b.N2_185871_26329
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P80_81b.N2_185871_253226
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P80_81b.N2_185871_6872
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P80_81b.N2_185871_126393
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P80_81b.N2_185871_141374
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P80_81b.N2_185871_94237
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P80_81b.N2_185871_33152
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P80_81b.N2_185871_240163
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P80_81b.N2_185871_175386
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P80_81b.N2_185871_224013
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P80_81b.N2_185871_9669
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P80_81b.N2_185871_124438
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P80_81b.N2_185871_172431
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P80_81b.N2_185871_251131
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P80_81b.N2_185871_216200
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P80_81b.N2_185871_48549
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P80_81b.N2_185871_83433
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P80_81b.N2_185871_264928
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P80_81b.N2_185871_135112
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P80_81b.N2_185871_48911
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P80_81b.N2_185871_114654
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P80_81b.N2_185871_1779
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P80_81b.N2_185871_255549
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P80_81b.N2_185871_246873
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P80_81b.N2_185871_228227
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P80_81b.N2_185871_194049
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P80_81b.N2_185871_63502
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P80_81b.N2_185871_133286
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P80_81b.N2_185871_180189
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P80_81b.N2_185871_246819
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P80_81b.N2_185871_8872
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P80_81b.N2_185871_197179
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P80_81b.N2_185871_85452
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P80_81b.N2_185871_193662
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P80_81b.N2_185871_197862
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P80_81b.N2_185871_51198
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P80_81b.N2_185871_16214
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P80_81b.N2_185871_4964
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P80_81b.N2_185871_219101
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P80_81b.N2_185871_90894

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem P80_81b_N1_185871 : P80_81b_cfg.sub 5 1 [(false,0,185871)] = 0 :=
  sub_succ_zero_kids P80_81b_cfg 4 1 [(false,0,185871)] [[(false,1,231320)],[(false,1,139225)],[(false,1,205788)],[(false,1,235894)],[(false,1,131191)],[(false,1,266135)],[(false,1,139062)],[(false,1,74484)],[(false,1,26329)],[(false,1,253226)],[(false,1,6872)],[(false,1,126393)],[(false,1,141374)],[(false,1,94237)],[(false,1,33152)],[(false,1,240163)],[(false,1,175386)],[(false,1,224013)],[(false,1,9669)],[(false,1,124438)],[(false,1,172431)],[(false,1,251131)],[(false,1,216200)],[(false,1,48549)],[(false,1,83433)],[(false,1,264928)],[(false,1,135112)],[(false,1,48911)],[(false,1,114654)],[(false,1,1779)],[(false,1,255549)],[(false,1,246873)],[(false,1,228227)],[(false,1,194049)],[(false,1,63502)],[(false,1,133286)],[(false,1,180189)],[(false,1,246819)],[(false,1,8872)],[(false,1,197179)],[(false,1,85452)],[(false,1,193662)],[(false,1,197862)],[(false,1,51198)],[(false,1,16214)],[(false,1,4964)],[(false,1,219101)],[(false,1,90894)]]
    (by
      intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact P80_81b_N2_185871_231320
      · exact P80_81b_N2_185871_139225
      · exact P80_81b_N2_185871_205788
      · exact P80_81b_N2_185871_235894
      · exact P80_81b_N2_185871_131191
      · exact P80_81b_N2_185871_266135
      · exact P80_81b_N2_185871_139062
      · exact P80_81b_N2_185871_74484
      · exact P80_81b_N2_185871_26329
      · exact P80_81b_N2_185871_253226
      · exact P80_81b_N2_185871_6872
      · exact P80_81b_N2_185871_126393
      · exact P80_81b_N2_185871_141374
      · exact P80_81b_N2_185871_94237
      · exact P80_81b_N2_185871_33152
      · exact P80_81b_N2_185871_240163
      · exact P80_81b_N2_185871_175386
      · exact P80_81b_N2_185871_224013
      · exact P80_81b_N2_185871_9669
      · exact P80_81b_N2_185871_124438
      · exact P80_81b_N2_185871_172431
      · exact P80_81b_N2_185871_251131
      · exact P80_81b_N2_185871_216200
      · exact P80_81b_N2_185871_48549
      · exact P80_81b_N2_185871_83433
      · exact P80_81b_N2_185871_264928
      · exact P80_81b_N2_185871_135112
      · exact P80_81b_N2_185871_48911
      · exact P80_81b_N2_185871_114654
      · exact P80_81b_N2_185871_1779
      · exact P80_81b_N2_185871_255549
      · exact P80_81b_N2_185871_246873
      · exact P80_81b_N2_185871_228227
      · exact P80_81b_N2_185871_194049
      · exact P80_81b_N2_185871_63502
      · exact P80_81b_N2_185871_133286
      · exact P80_81b_N2_185871_180189
      · exact P80_81b_N2_185871_246819
      · exact P80_81b_N2_185871_8872
      · exact P80_81b_N2_185871_197179
      · exact P80_81b_N2_185871_85452
      · exact P80_81b_N2_185871_193662
      · exact P80_81b_N2_185871_197862
      · exact P80_81b_N2_185871_51198
      · exact P80_81b_N2_185871_16214
      · exact P80_81b_N2_185871_4964
      · exact P80_81b_N2_185871_219101
      · exact P80_81b_N2_185871_90894)
    (by decide +kernel)

end CFSG.LeanEval.Ore.Fi24S
