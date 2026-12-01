module

public import LeanEval.Ore.Sporadic.B3B.NineFDef

public import LeanEval.Ore.Sporadic.B3B.NineF1Chk0
public import LeanEval.Ore.Sporadic.B3B.NineF1Chk1
public import LeanEval.Ore.Sporadic.B3B.NineF1Chk2
public import LeanEval.Ore.Sporadic.B3B.NineF1Chk3
public import LeanEval.Ore.Sporadic.B3B.NineF1Chk4
public import LeanEval.Ore.Sporadic.B3B.NineF1Chk5
public import LeanEval.Ore.Sporadic.B3B.NineF1Chk6
public import LeanEval.Ore.Sporadic.B3B.NineF1Chk7
public import LeanEval.Ore.Sporadic.B3B.NineF1Chk8
public import LeanEval.Ore.Sporadic.B3B.NineF1Chk9
public import LeanEval.Ore.Sporadic.B3B.NineF1Chk10
public import LeanEval.Ore.Sporadic.B3B.NineF1Chk11
public import LeanEval.Ore.Sporadic.B3B.NineF1Chk12
public import LeanEval.Ore.Sporadic.B3B.NineQ0
public import LeanEval.Ore.Sporadic.B3B.NineH0
public import LeanEval.Ore.Sporadic.B3B.NineSyl2Inst

public section
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

namespace CFSG.LeanEval.Ore.B3B

theorem f1_full : ∀ idx < NH0, fOk repD1 treeQ0 NQ0 treeH0 idx = true := by
  intro idx hidx
  exact chkRange_spec (chkRange_append (by omega) (by omega) (chkRange_append (by omega) (by omega) (chkRange_append (by omega) (by omega) (chkRange_append (by omega) (by omega) (chkRange_append (by omega) (by omega) (chkRange_append (by omega) (by omega) (chkRange_append (by omega) (by omega) (chkRange_append (by omega) (by omega) (chkRange_append (by omega) (by omega) (chkRange_append (by omega) (by omega) (chkRange_append (by omega) (by omega) (chkRange_append (by omega) (by omega) f1_chk0 f1_chk1) f1_chk2) f1_chk3) f1_chk4) f1_chk5) f1_chk6) f1_chk7) f1_chk8) f1_chk9) f1_chk10) f1_chk11) f1_chk12) idx (by omega) hidx

theorem Fcls1 (hS : Nat.card S = 3317760) : ∀ a B : S, a * rep1 = rep1 * a → a * a * a = rep1 →
    B ∈ (Subgroup.closure {g : S | ∃ p ∈ gpQ0, p.2 = g} : Set S) → B ≠ 1 → B * a = a * B → B = negOne := by
  intro a B ha hcube hB hB1 hcomm
  have hle : Subgroup.closure {g : S | ∃ p ∈ gpH0, p.2 = g} ≤ Subgroup.centralizer ({rep1} : Set S) :=
    closure_le_centralizer rep1_rep gpH0_all (by decide +kernel)
  have hC : Nat.card (Subgroup.centralizer ({rep1} : Set S)) = NH0 := by
    have hc := card_S_rep1
    rw [hS] at hc
    simp only [orbN1, NH0] at hc ⊢
    omega
  have heq : Subgroup.closure {g : S | ∃ p ∈ gpH0, p.2 = g} = Subgroup.centralizer ({rep1} : Set S) :=
    Subgroup.eq_of_le_of_card_ge hle (by rw [(H0_card).1, hC])
  have haC : a ∈ Subgroup.closure {g : S | ∃ p ∈ gpH0, p.2 = g} := by
    rw [heq, Subgroup.mem_centralizer_iff]
    intro h hh; rw [Set.mem_singleton_iff] at hh; subst hh; exact ha.symm
  obtain ⟨idx, hidx, hX⟩ := (H0_card).2 a haC
  obtain ⟨j, hj, hY⟩ := (Q0_card).2 B hB
  exact fOk_sound rep1_rep hX hY hcube hcomm hB1 ⟨j, hj, rfl⟩ rfl (f1_full idx hidx)

end CFSG.LeanEval.Ore.B3B
