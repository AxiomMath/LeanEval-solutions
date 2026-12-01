module

public import LeanEval.Ore.Sporadic.B3B.NineFDef

public import LeanEval.Ore.Sporadic.B3B.NineF3Chk0
public import LeanEval.Ore.Sporadic.B3B.NineF3Chk1
public import LeanEval.Ore.Sporadic.B3B.NineF3Chk2
public import LeanEval.Ore.Sporadic.B3B.NineF3Chk3
public import LeanEval.Ore.Sporadic.B3B.NineF3Chk4
public import LeanEval.Ore.Sporadic.B3B.NineQ3
public import LeanEval.Ore.Sporadic.B3B.NineH3
public import LeanEval.Ore.Sporadic.B3B.NineSyl2Inst

public section
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

namespace CFSG.LeanEval.Ore.B3B

theorem f3_full : ∀ idx < NH3, fOk repD3 treeQ3 NQ3 treeH3 idx = true := by
  intro idx hidx
  exact chkRange_spec (chkRange_append (by omega) (by omega) (chkRange_append (by omega) (by omega) (chkRange_append (by omega) (by omega) (chkRange_append (by omega) (by omega) f3_chk0 f3_chk1) f3_chk2) f3_chk3) f3_chk4) idx (by omega) hidx

theorem Fcls3 (hS : Nat.card S = 3317760) : ∀ a B : S, a * rep3 = rep3 * a → a * a * a = rep3 →
    B ∈ (Subgroup.closure {g : S | ∃ p ∈ gpQ3, p.2 = g} : Set S) → B ≠ 1 → B * a = a * B → B = negOne := by
  intro a B ha hcube hB hB1 hcomm
  have hle : Subgroup.closure {g : S | ∃ p ∈ gpH3, p.2 = g} ≤ Subgroup.centralizer ({rep3} : Set S) :=
    closure_le_centralizer rep3_rep gpH3_all (by decide +kernel)
  have hC : Nat.card (Subgroup.centralizer ({rep3} : Set S)) = NH3 := by
    have hc := card_S_rep3
    rw [hS] at hc
    simp only [orbN3, NH3] at hc ⊢
    omega
  have heq : Subgroup.closure {g : S | ∃ p ∈ gpH3, p.2 = g} = Subgroup.centralizer ({rep3} : Set S) :=
    Subgroup.eq_of_le_of_card_ge hle (by rw [(H3_card).1, hC])
  have haC : a ∈ Subgroup.closure {g : S | ∃ p ∈ gpH3, p.2 = g} := by
    rw [heq, Subgroup.mem_centralizer_iff]
    intro h hh; rw [Set.mem_singleton_iff] at hh; subst hh; exact ha.symm
  obtain ⟨idx, hidx, hX⟩ := (H3_card).2 a haC
  obtain ⟨j, hj, hY⟩ := (Q3_card).2 B hB
  exact fOk_sound rep3_rep hX hY hcube hcomm hB1 ⟨j, hj, rfl⟩ rfl (f3_full idx hidx)

end CFSG.LeanEval.Ore.B3B
