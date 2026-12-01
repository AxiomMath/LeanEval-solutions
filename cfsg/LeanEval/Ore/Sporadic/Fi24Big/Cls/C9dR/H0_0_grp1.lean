module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_40
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_41
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_42
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_43
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_44
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_45
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_46
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_47
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_48
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_49
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_50
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_51
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_52
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_53
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_54
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_55
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_56
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_57
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_58
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_59
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_60
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_61
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_62
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_63
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_64
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_65
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_66
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_67
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_68
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_69
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_70
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_71
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_72
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_73
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_74
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_75
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_76
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_77
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_78
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_79

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C9dR_h0_0_g1 : ∀ p ∈ [(7099, 79), (7178, 1), (7179, 266), (7445, 267), (7712, 276), (7988, 46), (8034, 1), (8035, 44), (8079, 1), (8080, 239), (8319, 1), (8320, 272), (8592, 278), (8870, 276), (9146, 271), (9417, 272), (9689, 274), (9963, 273), (10236, 265), (10501, 271), (10772, 272), (11044, 121), (11165, 1), (11166, 24), (11190, 1), (11191, 270), (11461, 155), (11616, 1), (11617, 239), (11856, 1), (11857, 27), (11884, 1), (11885, 11), (11896, 1), (11897, 17), (11914, 1), (11915, 4), (11919, 1), (11920, 49), (11969, 1)], (((C9dR_cfg.Ts 3 (C9dR_cfg.E.mc (C9dR_cfg.E.mc (C9dR_cfg.E.mc C9dR_cfg.E.idC (repT 0 950)) [(false, 1, 36310)]) [(false, 2, 109736)])).drop p.1).take p.2).all ((fun t => C9dR_cfg.subT 2 3 (C9dR_cfg.E.mc (C9dR_cfg.E.mc (C9dR_cfg.E.mc C9dR_cfg.E.idC (repT 0 950)) [(false, 1, 36310)]) [(false, 2, 109736)]) t == 0)) = true := by
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact C9dR_h0_0_c40
  · exact C9dR_h0_0_c41
  · exact C9dR_h0_0_c42
  · exact C9dR_h0_0_c43
  · exact C9dR_h0_0_c44
  · exact C9dR_h0_0_c45
  · exact C9dR_h0_0_c46
  · exact C9dR_h0_0_c47
  · exact C9dR_h0_0_c48
  · exact C9dR_h0_0_c49
  · exact C9dR_h0_0_c50
  · exact C9dR_h0_0_c51
  · exact C9dR_h0_0_c52
  · exact C9dR_h0_0_c53
  · exact C9dR_h0_0_c54
  · exact C9dR_h0_0_c55
  · exact C9dR_h0_0_c56
  · exact C9dR_h0_0_c57
  · exact C9dR_h0_0_c58
  · exact C9dR_h0_0_c59
  · exact C9dR_h0_0_c60
  · exact C9dR_h0_0_c61
  · exact C9dR_h0_0_c62
  · exact C9dR_h0_0_c63
  · exact C9dR_h0_0_c64
  · exact C9dR_h0_0_c65
  · exact C9dR_h0_0_c66
  · exact C9dR_h0_0_c67
  · exact C9dR_h0_0_c68
  · exact C9dR_h0_0_c69
  · exact C9dR_h0_0_c70
  · exact C9dR_h0_0_c71
  · exact C9dR_h0_0_c72
  · exact C9dR_h0_0_c73
  · exact C9dR_h0_0_c74
  · exact C9dR_h0_0_c75
  · exact C9dR_h0_0_c76
  · exact C9dR_h0_0_c77
  · exact C9dR_h0_0_c78
  · exact C9dR_h0_0_c79

end CFSG.LeanEval.Ore.Fi24S
