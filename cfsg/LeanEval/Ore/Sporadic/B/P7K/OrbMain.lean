module

public import LeanEval.Ore.Sporadic.B.P7K.OrbA
public import LeanEval.Ore.Sporadic.B.P7K.OrbW0
public import LeanEval.Ore.Sporadic.B.P7K.OrbW1
public import LeanEval.Ore.Sporadic.B.P7K.OrbW2
public import LeanEval.Ore.Sporadic.B.P7K.OrbW3
public import LeanEval.Ore.Sporadic.B.P7K.OrbW4
public import LeanEval.Ore.Sporadic.B.P7K.OrbW5
public import LeanEval.Ore.Sporadic.B.P7K.OrbW6
public import LeanEval.Ore.Sporadic.B.P7K.OrbW7
public import LeanEval.Ore.Sporadic.B.P7K.OrbW8
public import LeanEval.Ore.Sporadic.B.P7K.OrbW9
public import LeanEval.Ore.Sporadic.B.P7K.OrbW10
public import LeanEval.Ore.Sporadic.B.P7K.OrbW11
public import LeanEval.Ore.Sporadic.B.P7K.OrbW12
public import LeanEval.Ore.Sporadic.B.P7K.OrbW13
public import LeanEval.Ore.Sporadic.B.P7K.OrbW14
public import LeanEval.Ore.Sporadic.B.P7K.OrbW15
public import LeanEval.Ore.Sporadic.B.P7K.OrbW16
public import LeanEval.Ore.Sporadic.B.P7K.OrbW17
public import LeanEval.Ore.Sporadic.B.P7K.OrbW18
public import LeanEval.Ore.Sporadic.B.P7K.OrbW19
public import LeanEval.Ore.Sporadic.B.P7K.OrbW20
public import LeanEval.Ore.Sporadic.B.P7K.OrbW21
public import LeanEval.Ore.Sporadic.B.P7K.OrbW22
public import LeanEval.Ore.Sporadic.B.P7K.OrbW23

/-!
# P7K: the orbit data (assembled)

`orb_main`: the vectors `φ j = c_j · B_W` (`c_j = cg j`) form the regular orbit of the generator
matrices `MS i`, injective, and `Seven.x` moves `φ 0`.
-/

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public section

namespace CFSG.LeanEval.Ore.P7K

open CFSG.LeanEval.Ore.CertKitBig CFSG.KC.BM CFSG.KC.BM.SL

theorem allAll : (List.range 80640).all chkAll = true := by
  refine all_of_cover (List.range 80640) chkAll [(0, 3360), (3360, 3360), (6720, 3360), (10080, 3360), (13440, 3360), (16800, 3360), (20160, 3360), (23520, 3360), (26880, 3360), (30240, 3360), (33600, 3360), (36960, 3360), (40320, 3360), (43680, 3360), (47040, 3360), (50400, 3360), (53760, 3360), (57120, 3360), (60480, 3360), (63840, 3360), (67200, 3360), (70560, 3360), (73920, 3360), (77280, 3360)] (by decide +kernel) ?_
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact orbW0
  · exact orbW1
  · exact orbW2
  · exact orbW3
  · exact orbW4
  · exact orbW5
  · exact orbW6
  · exact orbW7
  · exact orbW8
  · exact orbW9
  · exact orbW10
  · exact orbW11
  · exact orbW12
  · exact orbW13
  · exact orbW14
  · exact orbW15
  · exact orbW16
  · exact orbW17
  · exact orbW18
  · exact orbW19
  · exact orbW20
  · exact orbW21
  · exact orbW22
  · exact orbW23

theorem all_chk : ∀ k < 80640, chkB k = true ∧ chkS k = true := fun k hk => by
  have := List.all_eq_true.1 allAll k (List.mem_range.2 hk)
  simpa [chkAll] using this

end CFSG.LeanEval.Ore.P7K
