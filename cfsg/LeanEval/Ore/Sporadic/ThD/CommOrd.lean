module

public import LeanEval.Ore.Sporadic.Th.ABOrd
public import LeanEval.Ore.Sporadic.ThD.Rank

/-!
# Th, Ore: kernel checks for words in `a`, `b`: element order and rank invariants

For a word `w` (letters `1 = a`, otherwise `b`), `abW w` is the packed matrix of `abProd w`
(`Th5.mat_abProd`).  `ckOrd n ps w` checks `orderOf (abProd w) = n` (`ps` = prime divisors of `n`);
`fixRkN_of_cert` certifies `fixRkN ((abProd w)^d) k = r` from packed `P, Pi, Q, Qi` with
`P Pi = Q Qi = 1`, `P ((Z^d + 1)^k) Q = diag (1^r 0^(248-r))`.
-/

public section

namespace CFSG.LeanEval.Ore.ThD

open CFSG.Sporadic.Th CFSG.Sporadic.Th.Max3 CFSG.Sporadic.Th.Max3.AllConj CFSG.Sporadic.Bridge TauCeti
  CFSG.KC.Th CFSG.KC.Th.BigS CFSG.KC.Th.Spec CFSG.KC.Th.Spec.FwdRel CFSG.KC.ThCent CFSG.KD
  CFSG.KD.ThCent CFSG.KD.ThCent.L CertificateChecks CertificateChecks.KernelThList
  CFSG.LeanEval.Ore.Th5

local notation "𝕄" g:max =>
  ((Subtype.val g : GL (Fin 248) (ZMod 2)) : Matrix (Fin 248) (Fin 248) (ZMod 2))

set_option maxRecDepth 20000

/-- order check on packed matrices -/
@[expose] noncomputable def ckOrd (n : ℕ) (ps : List ℕ) (w : List ℕ) : Bool :=
  strictF (abW w) fun Z =>
    Nat.beq (powB ThS.c ThS.rm ThS.ONE Z n 6) ThS.ONE &&
      ps.all fun p => neB ThS.c ThS.rm ThS.ONE (powB ThS.c ThS.rm ThS.ONE Z (n / p) 6) ThS.ONE

theorem orderOf_abProd_of_ckOrd {w : List ℕ} {n : ℕ} {ps : List ℕ} (hn : n < 64) (hn0 : 0 < n)
    (hps : ∀ r, r.Prime → r ∣ n → r ∈ ps) (h : ckOrd n ps w = true) : orderOf (abProd w) = n := by
  obtain ⟨-, -, -, hk⟩ := KernelThCent.fwd_mats
  unfold ckOrd at h
  rw [strictF_eq] at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  have hZ := mat_abProd w
  refine orderOf_eq_of_pow_and_pow_div_prime hn0 ?_ ?_
  · apply mat_inj
    rw [mat_pow, hZ, ← pkMat_powB hk _ _ 6 (by omega), Nat.eq_of_beq_eq_true h1, pkMat_one hk]
    rfl
  · intro r hr hd
    have hne := h2 r (hps r hr hd)
    intro e
    have e' := congrArg (fun g : J => 𝕄 g) e
    simp only [mat_pow, hZ] at e'
    rw [← pkMat_powB hk _ _ 6 (by have := Nat.div_le_self n r; omega)] at e'
    have h1 : (𝕄 (1 : J)) = pkMat ThS.ONE := (pkMat_one hk).symm
    rw [h1] at e'
    exact neB_sound hk hne e'

theorem fixRkN_of_cert {w : List ℕ} {d k r P Pi Q Qi : ℕ} (hd : d < 64) (hk' : k < 64) (hr : r ≤ 248)
    (h1 : mulB (rep 1 256 248) (2 ^ 248 - 1) P Pi = rep 1 257 248)
    (h2 : mulB (rep 1 256 248) (2 ^ 248 - 1) Q Qi = rep 1 257 248)
    (h3 : mulB (rep 1 256 248) (2 ^ 248 - 1) (mulB (rep 1 256 248) (2 ^ 248 - 1) P
      (powB ThS.c ThS.rm ThS.ONE (powB ThS.c ThS.rm ThS.ONE (abW w) d 6 ^^^ rep 1 257 248) k 6)) Q =
        rep 1 257 r) :
    fixRkN ((thEquivJ.symm (abProd w)) ^ d) k = r := by
  obtain ⟨-, -, -, hk⟩ := KernelThCent.fwd_mats
  have key := rank_pkMat_of_cert hr h1 h2 h3
  have e1 : (𝕄 (thEquivJ ((thEquivJ.symm (abProd w)) ^ d))) = pkMat (powB ThS.c ThS.rm ThS.ONE (abW w) d 6) := by
    rw [map_pow, MulEquiv.apply_symm_apply, mat_pow, mat_abProd, ← pkMat_powB hk _ _ 6 (by omega)]
  have hone : pkMat (rep 1 257 248) = 1 := pkMat_one hk0
  unfold fixRkN
  rw [e1]
  have hsub : pkMat (powB ThS.c ThS.rm ThS.ONE (abW w) d 6) - 1 =
      pkMat (powB ThS.c ThS.rm ThS.ONE (abW w) d 6 ^^^ rep 1 257 248) := by
    rw [pkMat_xor, hone]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply]
    exact (by decide : ∀ x y : ZMod 2, x - y = x + y) _ _
  rw [hsub, ← pkMat_powB hk _ _ 6 (by omega)]
  exact key

theorem hps_of (n : ℕ) (ps : List ℕ) (hn : 0 < n)
    (h : ∀ r ∈ Finset.range (n + 1), r.Prime → r ∣ n → r ∈ ps) : ∀ r, r.Prime → r ∣ n → r ∈ ps :=
  fun r hr hd => h r (Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.le_of_dvd hn hd))) hr hd

end CFSG.LeanEval.Ore.ThD
