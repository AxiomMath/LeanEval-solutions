module

public import LeanEval.Ore.Sporadic.HN5b.OStab
public import LeanEval.Ore.Sporadic.HN5b.OFixChk
public import LeanEval.Ore.Sporadic.FixKit.Sound
public import LeanEval.Ore.Sporadic.FixKit.PopK21

/-! `|Fix_{Ω₂}(rep5b)| = 250`, from the FixKit kernel check. -/

public section

namespace HN5b

open CFSG.Sporadic.HNSchreier CFSG.KC.Benes CFSG.KC.YModel CFSG.KC.YModel.Sch

/-- the permutation of the letter `l` -/
noncomputable def sigL (l : ℕ) : Equiv.Perm (Fin 1539000) := MulAction.toPerm (letterJ l)

theorem LL_0 : LL 0 = Om.NA0 := by simp [LL]
theorem LL_1 : LL 1 = netRev 21 Om.NA0 := by simp [LL]
theorem LL_2 : LL 2 = Om.NB0 := by simp [LL]
theorem LL_3 : LL 3 = netRev 21 Om.NB0 := by simp [LL]

theorem hL : ∀ l < 4, Good 21 1539000 (LL l) ∧ netPerm 21 1539000 (LL l) = sigL l := by
  intro l hl
  have gA := Om.good_NA
  have gB := Om.good_NB
  interval_cases l
  · refine ⟨LL_0 ▸ gA, ?_⟩
    ext i
    rw [LL_0, netPerm_apply gA]
    exact (omega_aJ i).symm
  · refine ⟨LL_1 ▸ gA.netRev, ?_⟩
    ext i
    rw [LL_1, netPerm_apply gA.netRev, benesPerm_netRev]
    exact (omega_aJ_inv i).symm
  · refine ⟨LL_2 ▸ gB, ?_⟩
    ext i
    rw [LL_2, netPerm_apply gB]
    exact (omega_bJ i).symm
  · refine ⟨LL_3 ▸ gB.netRev, ?_⟩
    ext i
    rw [LL_3, netPerm_apply gB.netRev, benesPerm_netRev]
    exact (omega_bJ_inv i).symm

theorem prod_sigL (w : List ℕ) : (w.map sigL).prod = MulAction.toPerm (ev w) := by
  induction w with
  | nil => ext; simp [ev]
  | cons l w ih =>
    simp only [List.map_cons, List.prod_cons, ih, ev, sigL]
    ext i
    simp [mul_smul]

theorem fix_5b : Nat.card {x : Fin 1539000 // ev rep5bw • x = x} = 250 := by
  have := FixKit.fixOKP_sound (k := 21) (n := 1539000) (m := 4) (by norm_num) FixKit.popOK_K21 sigL LL hL fix_ok
  simpa [prod_sigL] using this

end HN5b
