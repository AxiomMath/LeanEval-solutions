module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P103_104.S_40
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P103_104.S_41
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P103_104.S_42
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P103_104.S_43
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P103_104.S_44
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P103_104.S_45
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P103_104.S_46
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P103_104.S_47
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P103_104.S_48
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P103_104.S_49
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P103_104.S_50
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P103_104.S_51
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P103_104.S_52
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P103_104.S_53
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P103_104.S_54
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P103_104.S_55
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P103_104.S_56
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P103_104.S_57
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P103_104.S_58
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P103_104.S_59
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P103_104.S_60
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P103_104.S_61
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P103_104.S_62
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P103_104.S_63
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P103_104.S_64
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P103_104.S_65
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P103_104.S_66
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P103_104.S_67
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P103_104.S_68
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P103_104.S_69
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P103_104.S_70
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P103_104.S_71
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P103_104.S_72
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P103_104.S_73
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P103_104.S_74
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P103_104.S_75
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P103_104.S_76
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P103_104.S_77
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P103_104.S_78
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P103_104.S_79

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem P103_104_scan_g1 : ∀ j, 40 ≤ j → j < 80 → (((P103_104_cfg.Ts 0 P103_104_cfg.E.idC).drop (j * 600)).take 600).all (okP P103_104_cfg) = true := by
  intro j h1 h2
  interval_cases j
  · exact P103_104_scan_c40
  · exact P103_104_scan_c41
  · exact P103_104_scan_c42
  · exact P103_104_scan_c43
  · exact P103_104_scan_c44
  · exact P103_104_scan_c45
  · exact P103_104_scan_c46
  · exact P103_104_scan_c47
  · exact P103_104_scan_c48
  · exact P103_104_scan_c49
  · exact P103_104_scan_c50
  · exact P103_104_scan_c51
  · exact P103_104_scan_c52
  · exact P103_104_scan_c53
  · exact P103_104_scan_c54
  · exact P103_104_scan_c55
  · exact P103_104_scan_c56
  · exact P103_104_scan_c57
  · exact P103_104_scan_c58
  · exact P103_104_scan_c59
  · exact P103_104_scan_c60
  · exact P103_104_scan_c61
  · exact P103_104_scan_c62
  · exact P103_104_scan_c63
  · exact P103_104_scan_c64
  · exact P103_104_scan_c65
  · exact P103_104_scan_c66
  · exact P103_104_scan_c67
  · exact P103_104_scan_c68
  · exact P103_104_scan_c69
  · exact P103_104_scan_c70
  · exact P103_104_scan_c71
  · exact P103_104_scan_c72
  · exact P103_104_scan_c73
  · exact P103_104_scan_c74
  · exact P103_104_scan_c75
  · exact P103_104_scan_c76
  · exact P103_104_scan_c77
  · exact P103_104_scan_c78
  · exact P103_104_scan_c79

end CFSG.LeanEval.Ore.Fi24S
