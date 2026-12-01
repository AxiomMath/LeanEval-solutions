module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C15b.L0_40
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C15b.L0_41
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C15b.L0_42
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C15b.L0_43
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C15b.L0_44
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C15b.L0_45
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C15b.L0_46
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C15b.L0_47
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C15b.L0_48
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C15b.L0_49
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C15b.L0_50
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C15b.L0_51
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C15b.L0_52
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C15b.L0_53
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C15b.L0_54
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C15b.L0_55
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C15b.L0_56
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C15b.L0_57
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C15b.L0_58
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C15b.L0_59
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C15b.L0_60
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C15b.L0_61
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C15b.L0_62
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C15b.L0_63
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C15b.L0_64
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C15b.L0_65
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C15b.L0_66
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C15b.L0_67
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C15b.L0_68
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C15b.L0_69
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C15b.L0_70
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C15b.L0_71
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C15b.L0_72
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C15b.L0_73
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C15b.L0_74
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C15b.L0_75
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C15b.L0_76
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C15b.L0_77
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C15b.L0_78
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C15b.L0_79

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C15b_lv0_g1 : ∀ j, 40 ≤ j → j < 80 → (((C15b_cfg.Ts 0 C15b_cfg.E.idC).drop (j * 411)).take 411).all (okT C15b_cfg (C15b_A 0) 0) = true := by
  intro j h1 h2
  interval_cases j
  · exact C15b_lv0_c40
  · exact C15b_lv0_c41
  · exact C15b_lv0_c42
  · exact C15b_lv0_c43
  · exact C15b_lv0_c44
  · exact C15b_lv0_c45
  · exact C15b_lv0_c46
  · exact C15b_lv0_c47
  · exact C15b_lv0_c48
  · exact C15b_lv0_c49
  · exact C15b_lv0_c50
  · exact C15b_lv0_c51
  · exact C15b_lv0_c52
  · exact C15b_lv0_c53
  · exact C15b_lv0_c54
  · exact C15b_lv0_c55
  · exact C15b_lv0_c56
  · exact C15b_lv0_c57
  · exact C15b_lv0_c58
  · exact C15b_lv0_c59
  · exact C15b_lv0_c60
  · exact C15b_lv0_c61
  · exact C15b_lv0_c62
  · exact C15b_lv0_c63
  · exact C15b_lv0_c64
  · exact C15b_lv0_c65
  · exact C15b_lv0_c66
  · exact C15b_lv0_c67
  · exact C15b_lv0_c68
  · exact C15b_lv0_c69
  · exact C15b_lv0_c70
  · exact C15b_lv0_c71
  · exact C15b_lv0_c72
  · exact C15b_lv0_c73
  · exact C15b_lv0_c74
  · exact C15b_lv0_c75
  · exact C15b_lv0_c76
  · exact C15b_lv0_c77
  · exact C15b_lv0_c78
  · exact C15b_lv0_c79

end CFSG.LeanEval.Ore.Fi24S
