module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_40
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_41
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_42
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_43
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_44
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_45
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_46
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_47
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_48
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_49
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_50
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_51
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_52
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_53
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_54
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_55
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_56
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_57
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_58
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_59
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_60
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_61
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_62
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_63
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_64
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_65
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_66
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_67
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_68
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_69
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_70
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_71
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_72
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_73
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_74
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_75
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_76
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_77
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_78
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_79

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C9dR_a3_g1 : ∀ p ∈ [(10909, 270), (11179, 270), (11449, 283), (11732, 269), (12001, 272), (12273, 273), (12546, 271), (12817, 269), (13086, 281), (13367, 270), (13637, 272), (13909, 270), (14179, 275), (14454, 273), (14727, 276), (15003, 270), (15273, 269), (15542, 273), (15815, 273), (16088, 274), (16362, 275), (16637, 276), (16913, 270), (17183, 268), (17451, 275), (17726, 275), (18001, 274), (18275, 270), (18545, 273), (18818, 272), (19090, 273), (19363, 270), (19633, 272), (19905, 276), (20181, 274), (20455, 272), (20727, 274), (21001, 278), (21279, 275), (21554, 273)], (((C9dR_cfg.Ts 3 C9dR_cfg.E.idC).drop p.1).take p.2).all (clsTo C9dR_cfg (C9dR_A 3) (C9dR_V 3) 3) = true := by
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact C9dR_a3_c40
  · exact C9dR_a3_c41
  · exact C9dR_a3_c42
  · exact C9dR_a3_c43
  · exact C9dR_a3_c44
  · exact C9dR_a3_c45
  · exact C9dR_a3_c46
  · exact C9dR_a3_c47
  · exact C9dR_a3_c48
  · exact C9dR_a3_c49
  · exact C9dR_a3_c50
  · exact C9dR_a3_c51
  · exact C9dR_a3_c52
  · exact C9dR_a3_c53
  · exact C9dR_a3_c54
  · exact C9dR_a3_c55
  · exact C9dR_a3_c56
  · exact C9dR_a3_c57
  · exact C9dR_a3_c58
  · exact C9dR_a3_c59
  · exact C9dR_a3_c60
  · exact C9dR_a3_c61
  · exact C9dR_a3_c62
  · exact C9dR_a3_c63
  · exact C9dR_a3_c64
  · exact C9dR_a3_c65
  · exact C9dR_a3_c66
  · exact C9dR_a3_c67
  · exact C9dR_a3_c68
  · exact C9dR_a3_c69
  · exact C9dR_a3_c70
  · exact C9dR_a3_c71
  · exact C9dR_a3_c72
  · exact C9dR_a3_c73
  · exact C9dR_a3_c74
  · exact C9dR_a3_c75
  · exact C9dR_a3_c76
  · exact C9dR_a3_c77
  · exact C9dR_a3_c78
  · exact C9dR_a3_c79

end CFSG.LeanEval.Ore.Fi24S
