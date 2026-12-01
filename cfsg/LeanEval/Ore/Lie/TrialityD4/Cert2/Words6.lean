module

public import LeanEval.Ore.Lie.TrialityD4.Cert2.WordsDef

@[expose] public section

namespace CFSG.LeanEval.Ore.TrialityD4Cert2

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem permOf_6_eq : permOf 6 = wordPerm [2, (-1), (-2), (-1), (-2), (-2), (-2), (-1), (-2), (-2), (-2), (-2), 1, 2, 2, 2, 2, 1, 2, 2, 2, 1, 2, 2, 1, 2, 2, (-1), (-2), (-1), (-1), (-2), (-2), (-1), (-2), (-2)] := by
  have hL : ∀ i : Fin 819, evalIdx [3, 1, 4, 0, 3, 1, 4, 0, 2, 3, 3, 1, 4, 0, 3, 1, 4, 0, 2, 3, 2, 3, 3, 1, 4, 0, 2, 3, 0, 4, 1, 3, 0, 4, 1, 3, 3, 2, 0, 4, 1, 3, 0, 4, 1, 3, 3, 2, 0, 4, 1, 3, 0, 4, 1, 3, 0, 4, 1, 3, 3, 2, 0, 4, 1, 3, 0, 4, 1, 3, 0, 4, 1, 3, 0, 4, 1, 3, 3, 2, 3, 1, 4, 0, 3, 1, 4, 0, 3, 1, 4, 0, 3, 1, 4, 0, 2, 3, 3, 1, 4, 0, 3, 1, 4, 0, 3, 1, 4, 0, 2, 3, 3, 1, 4, 0, 2, 3, 0, 4, 1, 3] i = permOf 6 i := by decide +kernel
  have hw : (([2, (-1), (-2), (-1), (-2), (-2), (-2), (-1), (-2), (-2), (-2), (-2), 1, 2, 2, 2, 2, 1, 2, 2, 2, 1, 2, 2, 1, 2, 2, (-1), (-2), (-1), (-1), (-2), (-2), (-1), (-2), (-2)] : List ℤ).reverse.flatMap letterList) = [3, 1, 4, 0, 3, 1, 4, 0, 2, 3, 3, 1, 4, 0, 3, 1, 4, 0, 2, 3, 2, 3, 3, 1, 4, 0, 2, 3, 0, 4, 1, 3, 0, 4, 1, 3, 3, 2, 0, 4, 1, 3, 0, 4, 1, 3, 3, 2, 0, 4, 1, 3, 0, 4, 1, 3, 0, 4, 1, 3, 3, 2, 0, 4, 1, 3, 0, 4, 1, 3, 0, 4, 1, 3, 0, 4, 1, 3, 3, 2, 3, 1, 4, 0, 3, 1, 4, 0, 3, 1, 4, 0, 3, 1, 4, 0, 2, 3, 3, 1, 4, 0, 3, 1, 4, 0, 3, 1, 4, 0, 2, 3, 3, 1, 4, 0, 2, 3, 0, 4, 1, 3] := by decide
  rw [wordPerm_eq, hw]
  exact permOf_eq_of_eval 6 _ hL

end CFSG.LeanEval.Ore.TrialityD4Cert2
