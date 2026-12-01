module

public import LeanEval.Ore.Sporadic.J4Two.Lin
public import LeanEval.Ore.Sporadic.J4Two.DataA
public import LeanEval.Ore.Sporadic.J4Two.DataB
public import LeanEval.Ore.Sporadic.J4Two.DataC0
public import LeanEval.Ore.Sporadic.J4Two.DataC1

/-!
# J4-2: kernel-checked certificates (all on image lists / 11-bit numbers)
-/

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0
set_option maxRecDepth 100000

public section

namespace CFSG.LeanEval.Ore.J4Two

open CFSG.Sporadic.J4 CFSG.Sporadic.J4.QT

/-- decode a letter code -/
@[expose] def letterOf (n : Nat) : Int :=
  if n = 0 then 1 else if n = 1 then 2 else if n = 2 then 3 else if n = 3 then -1
  else if n = 4 then -2 else -3

/-- decode a word -/
@[expose] def dw (w : List Nat) : List Int := w.map letterOf

theorem letterOf_mem (n : Nat) : letterOf n ∈ letters := by
  unfold letterOf letters
  split_ifs <;> simp

theorem dw_letters (w : List Nat) : ∀ ℓ ∈ dw w, ℓ ∈ letters := by
  intro ℓ h
  simp only [dw, List.mem_map] at h
  obtain ⟨n, -, rfl⟩ := h
  exact letterOf_mem n

/-- image list of the `j`-th generator of the Sylow 2-subgroup -/
@[expose] def Gtab (j : Nat) : List Nat := pw (dw (gwords.getD j []))

/-- product of generators along a word of generator indices -/
@[expose] def prodG (w : List Nat) : List Nat := w.foldr (fun j acc => pmul (Gtab j) acc) idl

/-- `Rtab c`: image list of the class representative `⁅a_c, b_c⁆` -/
@[expose] def Rtab (c : Nat) : List Nat :=
  pw (dw (pairA.getD c []) ++ dw (pairB.getD c []) ++ invWord (dw (pairA.getD c [])) ++
    invWord (dw (pairB.getD c [])))

/-- code of an image list -/
@[expose] def codeL (l : List Nat) : Nat := l.foldr (fun x acc => x + 24 * acc) 0

/-- conjugator word of the `k`-th element -/
@[expose] def Yw (k : Nat) : List Nat := if k < 512 then Ydat0.getD k [] else Ydat1.getD (k - 512) []

@[expose] def chkL : Bool := (List.range 1024).all fun k => Ldat.getD k [] == prodG (Wdat.getD k [])

@[expose] def chkSorted : Bool :=
  (List.range 1023).all fun k => decide (codeL (Ldat.getD k []) < codeL (Ldat.getD (k + 1) []))

@[expose] def chkClosure : Bool := (List.range 1024).all fun k => (List.range 4).all fun j =>
  decide ((Idat.getD k []).getD j 0 < 1024) &&
    (Ldat.getD ((Idat.getD k []).getD j 0) [] == pmul (Ldat.getD k []) (Gtab j))

@[expose] def chkId : Bool := Ldat.contains idl && Wdat.all (fun w => w.all (fun j => decide (j < 4)))

@[expose] def chkLen : Bool := Ldat.length == 1024 && Wdat.length == 1024

@[expose] def chkY : Bool := (List.range 1024).all fun k =>
  decide (Cdat.getD k 0 < 7) &&
    (pmul (pw (dw (Yw k))) (Ldat.getD k []) == pmul (Rtab (Cdat.getD k 0)) (pw (dw (Yw k))))

@[expose] def chkBasis : Bool := (List.range 7).all fun c => (List.range 11).all fun j =>
  fmap (dw (pairA.getD c [])) (dw (pairB.getD c [])) ((solU.getD c []).getD j 0) ((solV.getD c []).getD j 0) ==
    2 ^ j


end CFSG.LeanEval.Ore.J4Two
