module

public import LeanEval.Ore.Sporadic.CertKitBig.Trees
public import LeanEval.Ore.Sporadic.HeC.SetsData
public import LeanEval.Ore.Sporadic.HeC.ChainData

/-!
# He: the stabiliser chain tables and their kernel-checked facts

`HD` is the Schreier-tree data; the Boolean checks below are evaluated by `decide +kernel`.
-/

public section

namespace CFSG.LeanEval.Ore.HeC

open CFSG.LeanEval.Ore.CertKitBig

/-- the `p`-th 12-bit digit -/
@[expose] def pk (W p : ℕ) : ℕ := (W >>> (12 * p)) % 4096

@[expose] def HD : TreeData 2058 5 where
  nl := NL
  Lt l p := pk (LTn.getD l 0) p
  Li l p := pk (LIn.getD l 0) p
  cnt i := CNTn.getD i 0
  par i k := pk (PARn.getD i 0) k
  lab i k := pk (LABn.getD i 0) k

@[expose] def posH (i q : ℕ) : ℕ := pk (POSn.getD i 0) q

@[expose] def lab0H (r : ℕ) : ℕ := pk LAB0n r

/-- words: `foldr` evaluation of a letter word -/
@[expose] def evalW : List (ℕ × Bool) → ℕ → ℕ
  | [], p => p
  | (u, s) :: w, p => if s then HD.Li u (evalW w p) else HD.Lt u (evalW w p)

/-- words: inverse evaluation -/
@[expose] def evalWi : List (ℕ × Bool) → ℕ → ℕ
  | [], p => p
  | (u, s) :: w, p => evalWi w (if s then HD.Lt u p else HD.Li u p)

@[expose] def letOK : Bool := (List.range NL).all fun l => (List.range 2058).all fun p =>
  decide (HD.Li l p < 2058) && (HD.Lt l (HD.Li l p) == p)

@[expose] def l01OK : Bool := (List.range 2058).all fun p =>
  (HD.Lt 0 p == tA.getD p 0) && (HD.Lt 1 p == tB.getD p 0)

@[expose] def slpOK : Bool := (List.range (NL - 2)).all fun j =>
  (LWs.getD j []).all (fun us => decide (us.1 < j + 2)) &&
  (List.range 2058).all fun p =>
    (HD.Lt (j + 2) p == evalW (LWs.getD j []) p) && (HD.Li (j + 2) p == evalWi (LWs.getD j []) p)

@[expose] def shapeOK : Bool := (List.range 5).all fun i => (List.range (HD.cnt i)).all fun k =>
  decide (k = 0) || (decide (HD.par i k < k) && decide (HD.lab i k < NL))

@[expose] def fixOK : Bool := (List.range 5).all fun i => (List.range (HD.cnt i)).all fun k =>
  (List.range i).all fun j => HD.tev i k j == j

@[expose] def posOK : Bool := (List.range 5).all fun i => (List.range (HD.cnt i)).all fun k =>
  posH i (HD.tev i k i) == k

@[expose] def pos0OK : Bool := (List.range 2058).all fun p =>
  decide (posH 0 p < HD.cnt 0) && (HD.tev 0 (posH 0 p) 0 == p)

@[expose] def usedOK : Bool := (List.range 5).all fun i => decide (i = 0) ||
  (List.range (HD.cnt i)).all fun k => decide (k = 0) || USED1.contains (HD.lab i k)

@[expose] def lab0OK : Bool := USED1.all fun l => (List.range 2058).all fun r =>
  lab0H (HD.Lt l r) == lab0H r

@[expose] def cardOK : Bool := decide (prodC HD.cnt 0 5 = 4030387200)

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
theorem letOK_true : letOK = true := by decide +kernel

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
theorem l01OK_true : l01OK = true := by decide +kernel

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
theorem slpOK_true : slpOK = true := by decide +kernel

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
theorem shapeOK_true : shapeOK = true := by decide +kernel

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
theorem fixOK_true : fixOK = true := by decide +kernel

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
theorem posOK_true : posOK = true := by decide +kernel

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
theorem pos0OK_true : pos0OK = true := by decide +kernel

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
theorem usedOK_true : usedOK = true := by decide +kernel

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
theorem lab0OK_true : lab0OK = true := by decide +kernel

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
theorem cardOK_true : cardOK = true := by decide +kernel

end CFSG.LeanEval.Ore.HeC
