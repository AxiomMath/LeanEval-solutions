module

public import LeanEval.Ore.Sporadic.B.P7K.Main
public import LeanEval.Ore.Sporadic.B.P7K.WLet0
public import LeanEval.Ore.Sporadic.B.P7K.WLet1
public import LeanEval.Ore.Sporadic.B.P7K.WLet2
public import LeanEval.Ore.Sporadic.B.P7K.WLet3
public import LeanEval.Ore.Sporadic.B.P7K.WLet4
public import LeanEval.Ore.Sporadic.B.P7K.WLet5
public import LeanEval.Ore.Sporadic.B.P7K.WLet6
public import LeanEval.Ore.Sporadic.B.P7K.WLet7
public import LeanEval.Ore.Sporadic.B.P7K.WLet8
public import LeanEval.Ore.Sporadic.B.P7K.WShape0
public import LeanEval.Ore.Sporadic.B.P7K.WShape1
public import LeanEval.Ore.Sporadic.B.P7K.WShape2
public import LeanEval.Ore.Sporadic.B.P7K.WShape3
public import LeanEval.Ore.Sporadic.B.P7K.WShape4
public import LeanEval.Ore.Sporadic.B.P7K.WShape5
public import LeanEval.Ore.Sporadic.B.P7K.WShape6
public import LeanEval.Ore.Sporadic.B.P7K.WShape7
public import LeanEval.Ore.Sporadic.B.P7K.WShape8
public import LeanEval.Ore.Sporadic.B.P7K.WPos0
public import LeanEval.Ore.Sporadic.B.P7K.WPos1
public import LeanEval.Ore.Sporadic.B.P7K.WPos2
public import LeanEval.Ore.Sporadic.B.P7K.WPos3
public import LeanEval.Ore.Sporadic.B.P7K.WPos4
public import LeanEval.Ore.Sporadic.B.P7K.WPos5
public import LeanEval.Ore.Sporadic.B.P7K.WPos6
public import LeanEval.Ore.Sporadic.B.P7K.WPos7
public import LeanEval.Ore.Sporadic.B.P7K.WPos8
public import LeanEval.Ore.Sporadic.B.P7K.WForest0
public import LeanEval.Ore.Sporadic.B.P7K.WForest1
public import LeanEval.Ore.Sporadic.B.P7K.WForest2
public import LeanEval.Ore.Sporadic.B.P7K.WForest3
public import LeanEval.Ore.Sporadic.B.P7K.WForest4
public import LeanEval.Ore.Sporadic.B.P7K.WForest5
public import LeanEval.Ore.Sporadic.B.P7K.WForest6
public import LeanEval.Ore.Sporadic.B.P7K.WForest7
public import LeanEval.Ore.Sporadic.B.P7K.WForest8

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public section

namespace CFSG.LeanEval.Ore.P7K

open CFSG.LeanEval.Ore.CertKitBig

theorem allLet : (List.range 80640).all chkLet = true := by
  refine all_of_cover (List.range 80640) chkLet [(0, 10000), (10000, 10000), (20000, 10000), (30000, 10000), (40000, 10000), (50000, 10000), (60000, 10000), (70000, 10000), (80000, 640)] (by decide +kernel) ?_
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact wLet0
  · exact wLet1
  · exact wLet2
  · exact wLet3
  · exact wLet4
  · exact wLet5
  · exact wLet6
  · exact wLet7
  · exact wLet8

theorem allShape : (List.range 80640).all chkShape = true := by
  refine all_of_cover (List.range 80640) chkShape [(0, 10000), (10000, 10000), (20000, 10000), (30000, 10000), (40000, 10000), (50000, 10000), (60000, 10000), (70000, 10000), (80000, 640)] (by decide +kernel) ?_
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact wShape0
  · exact wShape1
  · exact wShape2
  · exact wShape3
  · exact wShape4
  · exact wShape5
  · exact wShape6
  · exact wShape7
  · exact wShape8

theorem allPos : (List.range 80640).all chkPos = true := by
  refine all_of_cover (List.range 80640) chkPos [(0, 10000), (10000, 10000), (20000, 10000), (30000, 10000), (40000, 10000), (50000, 10000), (60000, 10000), (70000, 10000), (80000, 640)] (by decide +kernel) ?_
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact wPos0
  · exact wPos1
  · exact wPos2
  · exact wPos3
  · exact wPos4
  · exact wPos5
  · exact wPos6
  · exact wPos7
  · exact wPos8

theorem allForest : (List.range 80640).all chkForest = true := by
  refine all_of_cover (List.range 80640) chkForest [(0, 10000), (10000, 10000), (20000, 10000), (30000, 10000), (40000, 10000), (50000, 10000), (60000, 10000), (70000, 10000), (80000, 640)] (by decide +kernel) ?_
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact wForest0
  · exact wForest1
  · exact wForest2
  · exact wForest3
  · exact wForest4
  · exact wForest5
  · exact wForest6
  · exact wForest7
  · exact wForest8

theorem allOrd : (List.range 27).all chkOrd = true := by decide +kernel

theorem allWord : (List.range 12).all chkWord = true := by decide +kernel

theorem chk_all : Chk where
  let_ := fun x hx => List.all_eq_true.1 allLet x (List.mem_range.2 hx)
  shape := fun x hx => List.all_eq_true.1 allShape x (List.mem_range.2 hx)
  pos := fun x hx => List.all_eq_true.1 allPos x (List.mem_range.2 hx)
  forest := fun x hx => List.all_eq_true.1 allForest x (List.mem_range.2 hx)
  ord := fun x hx => List.all_eq_true.1 allOrd x (List.mem_range.2 hx)
  word := fun x hx => List.all_eq_true.1 allWord x (List.mem_range.2 hx)

end CFSG.LeanEval.Ore.P7K
