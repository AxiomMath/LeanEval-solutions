module

public import LeanEval.Ore.Sporadic.Fi23.Tab.Sound
public import LeanEval.Ore.Sporadic.Fi23.Tab.ChkA
public import LeanEval.Ore.Sporadic.Fi23.Tab.ChkD0
public import LeanEval.Ore.Sporadic.Fi23.Tab.ChkD1
public import LeanEval.Ore.Sporadic.Fi23.Tab.ChkD2

/-!
# Fi23 compact tables as a `Fi23Tables` instance (`Fi23Tab.fast`)
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi23Tab

open CFSG.KC.Enum CFSG.KD.Fi23K CFSG.KC.Fi23K CFSG.KS.PEnum CFSG.LeanEval.Ore.Fi23S
  CFSG.Perm CFSG.Perm.Native

theorem allN_beq {n : ℕ} {f g : ℕ → ℕ} (h : allN n (fun j => Nat.beq (f j) (g j)) = true) :
    ∀ j < n, f j = g j := fun j hj =>
  Nat.eq_of_beq_eq_true (CFSG.KS.Raw.Orb.allN_iff.1 h j hj)

theorem LTchk : ∀ l < 24, chkLT l = true := by
  intro l hl
  interval_cases l
  exacts [chkLT_0, chkLT_1, chkLT_2, chkLT_3, chkLT_4, chkLT_5, chkLT_6, chkLT_7, chkLT_8,
    chkLT_9, chkLT_10, chkLT_11, chkLT_12, chkLT_13, chkLT_14, chkLT_15, chkLT_16, chkLT_17,
    chkLT_18, chkLT_19, chkLT_20, chkLT_21, chkLT_22, chkLT_23]

theorem LT_ok : LTok := fun l hl => allN_beq (LTchk l hl)

theorem PLchk : ∀ i < 6, chkPL i = true := by
  intro i hi
  interval_cases i
  exacts [chkPL_0, chkPL_1, chkPL_2, chkPL_3, chkPL_4, chkPL_5]

theorem PL_ok (i : ℕ) (hi : i < 6) : PLok i := by
  intro k hk
  have h := CFSG.KS.Raw.Orb.allN_iff.1 (PLchk i hi) k hk
  rw [CFSG.KS.Raw.Orb.bAnd_eq, Bool.and_eq_true] at h
  exact ⟨Nat.eq_of_beq_eq_true h.1, Nat.eq_of_beq_eq_true h.2⟩

theorem PSchk : ∀ i < 6, chkPS i = true := by
  intro i hi
  interval_cases i
  exacts [chkPS_0, chkPS_1, chkPS_2, chkPS_3, chkPS_4, chkPS_5]

theorem PS_ok (i : ℕ) (hi : i < 6) : ∀ k < CNT i, posT i (r32 (PTSJ i) k) = k :=
  allN_beq (g := fun k => k) (PSchk i hi)

theorem POS0_ok : ∀ p < 31671, posT 0 p = r32 (POSJ 0) p := by
  intro p hp
  have := chunk_sound (f := fun r => Nat.beq (posT 0 r) (r32 (POSJ 0) r)) (lo := 0) (len := 31671)
    chkPOS0_all p (Nat.zero_le _) (by omega)
  exact Nat.eq_of_beq_eq_true this

theorem D_ok : ∀ r < 31671, dT r = Fi23S.dEv r := by
  intro r hr
  have key : ∀ lo len, chkD lo len = true → lo ≤ r → r < lo + len → dT r = Fi23S.dEv r :=
    fun lo len h h1 h2 =>
      Nat.eq_of_beq_eq_true (chunk_sound (f := fun r => Nat.beq (dT r) (Fi23S.dEv r)) h r h1 h2)
  rcases (by omega : r < 4096 ∨ (4096 ≤ r ∧ r < 8192) ∨ (8192 ≤ r ∧ r < 12288) ∨
      (12288 ≤ r ∧ r < 16384) ∨ (16384 ≤ r ∧ r < 20480) ∨ (20480 ≤ r ∧ r < 24576) ∨
      (24576 ≤ r ∧ r < 28672) ∨ 28672 ≤ r) with h | h | h | h | h | h | h | h
  · exact key 0 4096 chkD_0 (by omega) (by omega)
  · exact key 4096 4096 chkD_1 (by omega) (by omega)
  · exact key 8192 4096 chkD_2 (by omega) (by omega)
  · exact key 12288 4096 chkD_3 (by omega) (by omega)
  · exact key 16384 4096 chkD_4 (by omega) (by omega)
  · exact key 20480 4096 chkD_5 (by omega) (by omega)
  · exact key 24576 4096 chkD_6 (by omega) (by omega)
  · exact key 28672 2999 chkD_7 (by omega) (by omega)

theorem tev_root {i : ℕ} (hi : i < 6) {k : ℕ} (hk : k < CNT i) :
    Fi23S.tev i k i = r32 (PTSJ i) k := by
  have hs := tree_shape (i := i) hi
  have h1 := tevF_eq hi k k hk le_rfl i (by omega)
  have h2 := tauP_base hi hk
  unfold Fi23S.tev
  rw [h1]
  simpa [CertKitBig.app, show i < 31671 by omega] using h2

/-- the fast table layer -/
@[expose] def fast : Fi23Tables where
  tev := tevT
  tinv := tinvT
  pos0 := fun p => posT 0 p
  dEv := dT
  pos := posT
  h_tev := fun i hi k hk p hp => (tevR_eq hi LT_ok (PL_ok i hi) k k hk p hp).1
  h_tinv := fun i hi k hk p hp => (tinvR_eq hi LT_ok (PL_ok i hi) k k hk p hp).1
  h_pos0 := POS0_ok
  h_dEv := D_ok
  h_pos := fun i hi k hk => by
    rw [tev_root hi hk]; exact PS_ok i hi k hk

end CFSG.LeanEval.Ore.Fi23Tab

end
