module

public import LeanEval.Ore.Sporadic.B3B.NineFDef

public import LeanEval.Ore.Sporadic.B3B.NineF0Chk0
public import LeanEval.Ore.Sporadic.B3B.NineF0Chk1
public import LeanEval.Ore.Sporadic.B3B.NineF0Chk2
public import LeanEval.Ore.Sporadic.B3B.NineF0Chk3
public import LeanEval.Ore.Sporadic.B3B.NineF0Chk4
public import LeanEval.Ore.Sporadic.B3B.NineF0Chk5
public import LeanEval.Ore.Sporadic.B3B.NineF0Chk6
public import LeanEval.Ore.Sporadic.B3B.NineF0Chk7
public import LeanEval.Ore.Sporadic.B3B.NineF0Chk8
public import LeanEval.Ore.Sporadic.B3B.NineF0Chk9
public import LeanEval.Ore.Sporadic.B3B.NineF0Chk10
public import LeanEval.Ore.Sporadic.B3B.NineF0Chk11
public import LeanEval.Ore.Sporadic.B3B.NineF0Chk12
public import LeanEval.Ore.Sporadic.B3B.NineQ0
public import LeanEval.Ore.Sporadic.B3B.NineH0
public import LeanEval.Ore.Sporadic.B3B.NineSyl2Inst

public section
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

namespace CFSG.LeanEval.Ore.B3B

theorem f0_full : ∀ idx < NH0, fOk repD0 treeQ0 NQ0 treeH0 idx = true := by
  intro idx hidx
  exact chkRange_spec (chkRange_append (by omega) (by omega) (chkRange_append (by omega) (by omega) (chkRange_append (by omega) (by omega) (chkRange_append (by omega) (by omega) (chkRange_append (by omega) (by omega) (chkRange_append (by omega) (by omega) (chkRange_append (by omega) (by omega) (chkRange_append (by omega) (by omega) (chkRange_append (by omega) (by omega) (chkRange_append (by omega) (by omega) (chkRange_append (by omega) (by omega) (chkRange_append (by omega) (by omega) f0_chk0 f0_chk1) f0_chk2) f0_chk3) f0_chk4) f0_chk5) f0_chk6) f0_chk7) f0_chk8) f0_chk9) f0_chk10) f0_chk11) f0_chk12) idx (by omega) hidx

theorem Fcls0 (hS : Nat.card S = 3317760) : ∀ a B : S, a * rep0 = rep0 * a → a * a * a = rep0 →
    B ∈ (Subgroup.closure {g : S | ∃ p ∈ gpQ0, p.2 = g} : Set S) → B ≠ 1 → B * a = a * B → B = negOne := by
  intro a B ha hcube hB hB1 hcomm
  have hle : Subgroup.closure {g : S | ∃ p ∈ gpH0, p.2 = g} ≤ Subgroup.centralizer ({rep0} : Set S) :=
    closure_le_centralizer rep0_rep gpH0_all (by decide +kernel)
  have hC : Nat.card (Subgroup.centralizer ({rep0} : Set S)) = NH0 := by
    have hc := card_S_rep0
    rw [hS] at hc
    simp only [orbN0, NH0] at hc ⊢
    omega
  have heq : Subgroup.closure {g : S | ∃ p ∈ gpH0, p.2 = g} = Subgroup.centralizer ({rep0} : Set S) :=
    Subgroup.eq_of_le_of_card_ge hle (by rw [(H0_card).1, hC])
  have haC : a ∈ Subgroup.closure {g : S | ∃ p ∈ gpH0, p.2 = g} := by
    rw [heq, Subgroup.mem_centralizer_iff]
    intro h hh; rw [Set.mem_singleton_iff] at hh; subst hh; exact ha.symm
  obtain ⟨idx, hidx, hX⟩ := (H0_card).2 a haC
  obtain ⟨j, hj, hY⟩ := (Q0_card).2 B hB
  exact fOk_sound rep0_rep hX hY hcube hcomm hB1 ⟨j, hj, rfl⟩ rfl (f0_full idx hidx)

end CFSG.LeanEval.Ore.B3B
