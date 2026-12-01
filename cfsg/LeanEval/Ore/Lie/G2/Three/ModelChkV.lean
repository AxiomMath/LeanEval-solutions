module

public import LeanEval.Ore.Lie.G2.Three.ModelDefs

public section

namespace CFSG.LeanEval.Ore.G2S

open CFSG.RankThree.PartTwo.Census.Carrier.G2Three

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem VL_len : VL.length = 702 := by decide +kernel

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem VL_ok : VL.all (fun l => decide (l.length = 14) && l.all (fun x => decide (x < 3))) = true := by
  decide +kernel

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem VL_codes_nodup : (VL.map (fun l => l.foldr (fun x acc => x + 3 * acc) 0)).Nodup := by
  decide +kernel

theorem IMG_len : IMG.length = 4 ∧ ∀ k < 4, (IMG.getD k []).length = 702 := by decide +kernel

theorem sq_check : ∀ k < 4, sq14 (gensL.getD k []) = M2L.getD k [] := by decide +kernel

end CFSG.LeanEval.Ore.G2S
