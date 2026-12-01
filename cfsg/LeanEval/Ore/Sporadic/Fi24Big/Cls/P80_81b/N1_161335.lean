module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P80_81b.Defs
public import LeanEval.Ore.Sporadic.Fi24Big.ClsSplitK
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P80_81b.N2_161335_255635
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P80_81b.N2_161335_245251
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P80_81b.N2_161335_16275
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P80_81b.N2_161335_144316
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P80_81b.N2_161335_156938
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P80_81b.N2_161335_184900
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P80_81b.N2_161335_263812
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P80_81b.N2_161335_35490
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P80_81b.N2_161335_34914
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P80_81b.N2_161335_272553
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P80_81b.N2_161335_168901
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P80_81b.N2_161335_130615
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P80_81b.N2_161335_11551
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P80_81b.N2_161335_85550
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P80_81b.N2_161335_238609
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P80_81b.N2_161335_73113
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P80_81b.N2_161335_147810
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P80_81b.N2_161335_17557
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P80_81b.N2_161335_226990
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P80_81b.N2_161335_240265
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P80_81b.N2_161335_162283
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P80_81b.N2_161335_113273
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P80_81b.N2_161335_125898
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P80_81b.N2_161335_92298
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P80_81b.N2_161335_195477
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P80_81b.N2_161335_228465
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P80_81b.N2_161335_88818
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P80_81b.N2_161335_194756
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P80_81b.N2_161335_151366
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P80_81b.N2_161335_234045
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P80_81b.N2_161335_9759
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P80_81b.N2_161335_113724
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P80_81b.N2_161335_227232
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P80_81b.N2_161335_136199
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P80_81b.N2_161335_179299
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P80_81b.N2_161335_97221
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P80_81b.N2_161335_44294
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P80_81b.N2_161335_181441
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P80_81b.N2_161335_26115
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P80_81b.N2_161335_226474
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P80_81b.N2_161335_253400
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P80_81b.N2_161335_4444
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P80_81b.N2_161335_243896
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P80_81b.N2_161335_104964
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P80_81b.N2_161335_125755
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P80_81b.N2_161335_135625
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P80_81b.N2_161335_209075
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P80_81b.N2_161335_139096

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem P80_81b_N1_161335 : P80_81b_cfg.sub 5 1 [(false,0,161335)] = 0 :=
  sub_succ_zero_kids P80_81b_cfg 4 1 [(false,0,161335)] [[(false,1,255635)],[(false,1,245251)],[(false,1,16275)],[(false,1,144316)],[(false,1,156938)],[(false,1,184900)],[(false,1,263812)],[(false,1,35490)],[(false,1,34914)],[(false,1,272553)],[(false,1,168901)],[(false,1,130615)],[(false,1,11551)],[(false,1,85550)],[(false,1,238609)],[(false,1,73113)],[(false,1,147810)],[(false,1,17557)],[(false,1,226990)],[(false,1,240265)],[(false,1,162283)],[(false,1,113273)],[(false,1,125898)],[(false,1,92298)],[(false,1,195477)],[(false,1,228465)],[(false,1,88818)],[(false,1,194756)],[(false,1,151366)],[(false,1,234045)],[(false,1,9759)],[(false,1,113724)],[(false,1,227232)],[(false,1,136199)],[(false,1,179299)],[(false,1,97221)],[(false,1,44294)],[(false,1,181441)],[(false,1,26115)],[(false,1,226474)],[(false,1,253400)],[(false,1,4444)],[(false,1,243896)],[(false,1,104964)],[(false,1,125755)],[(false,1,135625)],[(false,1,209075)],[(false,1,139096)]]
    (by
      intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact P80_81b_N2_161335_255635
      · exact P80_81b_N2_161335_245251
      · exact P80_81b_N2_161335_16275
      · exact P80_81b_N2_161335_144316
      · exact P80_81b_N2_161335_156938
      · exact P80_81b_N2_161335_184900
      · exact P80_81b_N2_161335_263812
      · exact P80_81b_N2_161335_35490
      · exact P80_81b_N2_161335_34914
      · exact P80_81b_N2_161335_272553
      · exact P80_81b_N2_161335_168901
      · exact P80_81b_N2_161335_130615
      · exact P80_81b_N2_161335_11551
      · exact P80_81b_N2_161335_85550
      · exact P80_81b_N2_161335_238609
      · exact P80_81b_N2_161335_73113
      · exact P80_81b_N2_161335_147810
      · exact P80_81b_N2_161335_17557
      · exact P80_81b_N2_161335_226990
      · exact P80_81b_N2_161335_240265
      · exact P80_81b_N2_161335_162283
      · exact P80_81b_N2_161335_113273
      · exact P80_81b_N2_161335_125898
      · exact P80_81b_N2_161335_92298
      · exact P80_81b_N2_161335_195477
      · exact P80_81b_N2_161335_228465
      · exact P80_81b_N2_161335_88818
      · exact P80_81b_N2_161335_194756
      · exact P80_81b_N2_161335_151366
      · exact P80_81b_N2_161335_234045
      · exact P80_81b_N2_161335_9759
      · exact P80_81b_N2_161335_113724
      · exact P80_81b_N2_161335_227232
      · exact P80_81b_N2_161335_136199
      · exact P80_81b_N2_161335_179299
      · exact P80_81b_N2_161335_97221
      · exact P80_81b_N2_161335_44294
      · exact P80_81b_N2_161335_181441
      · exact P80_81b_N2_161335_26115
      · exact P80_81b_N2_161335_226474
      · exact P80_81b_N2_161335_253400
      · exact P80_81b_N2_161335_4444
      · exact P80_81b_N2_161335_243896
      · exact P80_81b_N2_161335_104964
      · exact P80_81b_N2_161335_125755
      · exact P80_81b_N2_161335_135625
      · exact P80_81b_N2_161335_209075
      · exact P80_81b_N2_161335_139096)
    (by decide +kernel)

end CFSG.LeanEval.Ore.Fi24S
