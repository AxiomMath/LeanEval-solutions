module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_40
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_41
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_42
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_43
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_44
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_45
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_46
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_47
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_48
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_49
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_50
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_51
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_52
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_53
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_54
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_55
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_56
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_57
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_58
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_59
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_60
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_61
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_62
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_63
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_64
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_65
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_66
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_67
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_68
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_69
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_70
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_71
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_72
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_73
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_74
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_75
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_76
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_77
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_78
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_79

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C36bH_lv3_g1 : ∀ j, 40 ≤ j → j < 80 → (((C36bH_cfg.Ts 3 C36bH_cfg.E.idC).drop (j * 347)).take 347).all (okT C36bH_cfg (C36bH_A 3) 3) = true := by
  intro j h1 h2
  interval_cases j
  · exact C36bH_lv3_c40
  · exact C36bH_lv3_c41
  · exact C36bH_lv3_c42
  · exact C36bH_lv3_c43
  · exact C36bH_lv3_c44
  · exact C36bH_lv3_c45
  · exact C36bH_lv3_c46
  · exact C36bH_lv3_c47
  · exact C36bH_lv3_c48
  · exact C36bH_lv3_c49
  · exact C36bH_lv3_c50
  · exact C36bH_lv3_c51
  · exact C36bH_lv3_c52
  · exact C36bH_lv3_c53
  · exact C36bH_lv3_c54
  · exact C36bH_lv3_c55
  · exact C36bH_lv3_c56
  · exact C36bH_lv3_c57
  · exact C36bH_lv3_c58
  · exact C36bH_lv3_c59
  · exact C36bH_lv3_c60
  · exact C36bH_lv3_c61
  · exact C36bH_lv3_c62
  · exact C36bH_lv3_c63
  · exact C36bH_lv3_c64
  · exact C36bH_lv3_c65
  · exact C36bH_lv3_c66
  · exact C36bH_lv3_c67
  · exact C36bH_lv3_c68
  · exact C36bH_lv3_c69
  · exact C36bH_lv3_c70
  · exact C36bH_lv3_c71
  · exact C36bH_lv3_c72
  · exact C36bH_lv3_c73
  · exact C36bH_lv3_c74
  · exact C36bH_lv3_c75
  · exact C36bH_lv3_c76
  · exact C36bH_lv3_c77
  · exact C36bH_lv3_c78
  · exact C36bH_lv3_c79

end CFSG.LeanEval.Ore.Fi24S
