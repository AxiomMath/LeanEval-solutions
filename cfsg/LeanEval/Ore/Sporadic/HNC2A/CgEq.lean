module

public import LeanEval.Ore.Sporadic.HNC2A.Conj8a
public import LeanEval.Ore.Sporadic.HNC2A.Conj10a
public import LeanEval.Ore.Sporadic.HNC2A.Conj22a
public import LeanEval.Ore.Sporadic.HNC2A.Conj40a
public import LeanEval.Ore.Sporadic.HNC2A.Conj40b
public import LeanEval.Ore.Sporadic.HNC2A.Words
public import LeanEval.Ore.Sporadic.HNC2A.WData
public import LeanEval.Ore.Sporadic.HNC2A.EqDefs

/-!
# HN, the block `C(2A)`: the conjugators are words in `a0, a1`, and `unpack cg` is the expanded `k`-word
-/

public section

set_option maxRecDepth 1000000

namespace CFSG.LeanEval.Ore.HNC2A

open CFSG.LeanEval.Ore.HNCls _root_.Ore.HNFix

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem cg_eq_8a : unpack cg_8a cgn_8a = kExp cand8a := by decide +kernel

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem cx_lt_8a : ∀ l ∈ unpack cx_8a cxn_8a, l < 4 := by decide +kernel

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem rep_lt_8a : ∀ l ∈ repW ⟨17, by norm_num⟩, l < 4 := by decide +kernel

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem cg_eq_10a : unpack cg_10a cgn_10a = kExp cand10a := by decide +kernel

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem cx_lt_10a : ∀ l ∈ unpack cx_10a cxn_10a, l < 4 := by decide +kernel

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem rep_lt_10a : ∀ l ∈ repW ⟨20, by norm_num⟩, l < 4 := by decide +kernel

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem cg_eq_22a : unpack cg_22a cgn_22a = kExp cand22a := by decide +kernel

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem cx_lt_22a : ∀ l ∈ unpack cx_22a cxn_22a, l < 4 := by decide +kernel

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem rep_lt_22a : ∀ l ∈ repW ⟨44, by norm_num⟩, l < 4 := by decide +kernel

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem cg_eq_40a : unpack cg_40a cgn_40a = kExp cand40a := by decide +kernel

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem cx_lt_40a : ∀ l ∈ unpack cx_40a cxn_40a, l < 4 := by decide +kernel

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem rep_lt_40a : ∀ l ∈ repW ⟨52, by norm_num⟩, l < 4 := by decide +kernel

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem cg_eq_40b : unpack cg_40b cgn_40b = kExp cand40b := by decide +kernel

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem cx_lt_40b : ∀ l ∈ unpack cx_40b cxn_40b, l < 4 := by decide +kernel

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem rep_lt_40b : ∀ l ∈ repW ⟨53, by norm_num⟩, l < 4 := by decide +kernel

end CFSG.LeanEval.Ore.HNC2A
