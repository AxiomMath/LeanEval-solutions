module

public import LeanEval.Ore.Sporadic.HNC2A.KpCard

/-!
# HN, the block `C(2A)`: the centraliser bounds in `PH` for the words of the five classes
-/

public section

set_option maxRecDepth 1000000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 1000000

namespace CFSG.LeanEval.Ore.HNC2A

open CFSG.LeanEval.Ore.HNCls _root_.Ore.HNFix CFSG.Sporadic.HNSchreier
open CFSG.LeanEval.Ore.CertKitFast.HNC2A.Q (data)

theorem kExp_append (u v : List ℕ) : kExp (u ++ v) = kExp u ++ kExp v := by
  simp [kExp]

theorem wordPH_nil : wordPH [] = 1 := Subtype.ext rfl

theorem wordPH_kExp_rep (w : List ℕ) (m : ℕ) : wordPH (kExp (rep w m)) = (wordPH (kExp w)) ^ m := by
  induction m with
  | zero => exact wordPH_nil.trans (pow_zero _).symm
  | succ m ih =>
    show wordPH (kExp (w ++ rep w m)) = _
    rw [kExp_append, wordPH_append, ih, pow_succ']

theorem pow_eq_z0 (c : List ℕ) (m : ℕ) (h : eqB (kExp (rep c m)) zW = true) :
    (wordPH (kExp c)) ^ m = z0 :=
  (wordPH_kExp_rep c m).symm.trans (Subtype.ext (eqB_sound (kExp_lt _) (kExp_lt zk) h))

theorem Nk_eq : ∀ k < data.K, data.Nk k = [80, 1000, 11, 20, 20, 1000].getD k 0 := by
  decide +kernel

theorem c2a_core (h2a : Nat.card (Subgroup.centralizer ({wordPH [0]} : Set PH)) ≤ 177408000) :
    ∃ (Q : Type) (_ : Group Q) (_ : Finite Q) (ψ : Kp →* Q) (τ : Fin data.K → Q),
      CExt Kp z0 ψ 177408000 ∧
      (∀ k : Fin data.K, ψ ⟨wordPH (kExp (qC.getD k [])), kExp_mem _⟩ = τ k) ∧
      (∀ k : Fin data.K, τ k ≠ 1) ∧
      (∀ k : Fin data.K, Nat.card (Subgroup.centralizer ({τ k} : Set Q)) ≤
        [80, 1000, 11, 20, 20, 1000].getD k 0) := by
  obtain ⟨ψ, hx, -, τ, h1, h2, h3⟩ := link data 11 (fun x σ => Iff.rfl) _ embD pOK_A pOK_B
    hkill_pts eq_z1 eq_z2 ne_z (by decide +kernel) decompOK_true labInvOK_true coverOK_true
    TsOK_true fxOK_true qW qC qU hW_ok hU_ok repOK_true classOK_all (hC_z0 h2a)
  refine ⟨_, inferInstance, inferInstance, ψ, τ, hx, h1, h2, fun k => ?_⟩
  rw [← Nk_eq k k.2]; exact h3 k

end CFSG.LeanEval.Ore.HNC2A
