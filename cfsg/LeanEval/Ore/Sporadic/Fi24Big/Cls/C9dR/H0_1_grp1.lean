module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_40
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_41
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_42
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_43
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_44
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_45
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_46
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_47
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_48
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_49
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_50
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_51
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_52
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_53
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_54
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_55
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_56
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_57
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_58
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_59
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_60
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_61
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_62
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_63
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_64
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_65
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_66
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_67
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_68
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_69
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_70
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_71
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_72
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_73
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_74
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_75
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_76
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_77
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_78
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_79

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C9dR_h0_1_g1 : ∀ p ∈ [(10986, 275), (11261, 273), (11534, 272), (11806, 270), (12076, 275), (12351, 273), (12624, 275), (12899, 276), (13175, 272), (13447, 277), (13724, 274), (13998, 270), (14268, 276), (14544, 277), (14821, 271), (15092, 276), (15368, 270), (15638, 276), (15914, 276), (16190, 280), (16470, 269), (16739, 274), (17013, 271), (17284, 275), (17559, 270), (17829, 272), (18101, 272), (18373, 277), (18650, 271), (18921, 274), (19195, 274), (19469, 268), (19737, 272), (20009, 270), (20279, 274), (20553, 274), (20827, 278), (21105, 276), (21381, 275), (21656, 277)], (((C9dR_cfg.Ts 3 (C9dR_cfg.E.mc (C9dR_cfg.E.mc (C9dR_cfg.E.mc C9dR_cfg.E.idC (repT 0 3484)) [(false, 1, 185025)]) [(false, 2, 30046)])).drop p.1).take p.2).all ((fun t => C9dR_cfg.subT 2 3 (C9dR_cfg.E.mc (C9dR_cfg.E.mc (C9dR_cfg.E.mc C9dR_cfg.E.idC (repT 0 3484)) [(false, 1, 185025)]) [(false, 2, 30046)]) t == 0)) = true := by
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact C9dR_h0_1_c40
  · exact C9dR_h0_1_c41
  · exact C9dR_h0_1_c42
  · exact C9dR_h0_1_c43
  · exact C9dR_h0_1_c44
  · exact C9dR_h0_1_c45
  · exact C9dR_h0_1_c46
  · exact C9dR_h0_1_c47
  · exact C9dR_h0_1_c48
  · exact C9dR_h0_1_c49
  · exact C9dR_h0_1_c50
  · exact C9dR_h0_1_c51
  · exact C9dR_h0_1_c52
  · exact C9dR_h0_1_c53
  · exact C9dR_h0_1_c54
  · exact C9dR_h0_1_c55
  · exact C9dR_h0_1_c56
  · exact C9dR_h0_1_c57
  · exact C9dR_h0_1_c58
  · exact C9dR_h0_1_c59
  · exact C9dR_h0_1_c60
  · exact C9dR_h0_1_c61
  · exact C9dR_h0_1_c62
  · exact C9dR_h0_1_c63
  · exact C9dR_h0_1_c64
  · exact C9dR_h0_1_c65
  · exact C9dR_h0_1_c66
  · exact C9dR_h0_1_c67
  · exact C9dR_h0_1_c68
  · exact C9dR_h0_1_c69
  · exact C9dR_h0_1_c70
  · exact C9dR_h0_1_c71
  · exact C9dR_h0_1_c72
  · exact C9dR_h0_1_c73
  · exact C9dR_h0_1_c74
  · exact C9dR_h0_1_c75
  · exact C9dR_h0_1_c76
  · exact C9dR_h0_1_c77
  · exact C9dR_h0_1_c78
  · exact C9dR_h0_1_c79

end CFSG.LeanEval.Ore.Fi24S
