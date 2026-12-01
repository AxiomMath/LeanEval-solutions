module

public import LeanEval.Ore.Sporadic.B3B.NineFDef

public import LeanEval.Ore.Sporadic.B3B.NineF2Chk0
public import LeanEval.Ore.Sporadic.B3B.NineF2Chk1
public import LeanEval.Ore.Sporadic.B3B.NineF2Chk2
public import LeanEval.Ore.Sporadic.B3B.NineF2Chk3
public import LeanEval.Ore.Sporadic.B3B.NineF2Chk4
public import LeanEval.Ore.Sporadic.B3B.NineF2Chk5
public import LeanEval.Ore.Sporadic.B3B.NineF2Chk6
public import LeanEval.Ore.Sporadic.B3B.NineF2Chk7
public import LeanEval.Ore.Sporadic.B3B.NineF2Chk8
public import LeanEval.Ore.Sporadic.B3B.NineF2Chk9
public import LeanEval.Ore.Sporadic.B3B.NineF2Chk10
public import LeanEval.Ore.Sporadic.B3B.NineF2Chk11
public import LeanEval.Ore.Sporadic.B3B.NineF2Chk12
public import LeanEval.Ore.Sporadic.B3B.NineF2Chk13
public import LeanEval.Ore.Sporadic.B3B.NineF2Chk14
public import LeanEval.Ore.Sporadic.B3B.NineF2Chk15
public import LeanEval.Ore.Sporadic.B3B.NineF2Chk16
public import LeanEval.Ore.Sporadic.B3B.NineF2Chk17
public import LeanEval.Ore.Sporadic.B3B.NineF2Chk18
public import LeanEval.Ore.Sporadic.B3B.NineF2Chk19
public import LeanEval.Ore.Sporadic.B3B.NineF2Chk20
public import LeanEval.Ore.Sporadic.B3B.NineF2Chk21
public import LeanEval.Ore.Sporadic.B3B.NineF2Chk22
public import LeanEval.Ore.Sporadic.B3B.NineF2Chk23
public import LeanEval.Ore.Sporadic.B3B.NineF2Chk24
public import LeanEval.Ore.Sporadic.B3B.NineF2Chk25
public import LeanEval.Ore.Sporadic.B3B.NineF2Chk26
public import LeanEval.Ore.Sporadic.B3B.NineF2Chk27
public import LeanEval.Ore.Sporadic.B3B.NineF2Chk28
public import LeanEval.Ore.Sporadic.B3B.NineF2Chk29
public import LeanEval.Ore.Sporadic.B3B.NineF2Chk30
public import LeanEval.Ore.Sporadic.B3B.NineF2Chk31
public import LeanEval.Ore.Sporadic.B3B.NineF2Chk32
public import LeanEval.Ore.Sporadic.B3B.NineF2Chk33
public import LeanEval.Ore.Sporadic.B3B.NineF2Chk34
public import LeanEval.Ore.Sporadic.B3B.NineQ2
public import LeanEval.Ore.Sporadic.B3B.NineH2
public import LeanEval.Ore.Sporadic.B3B.NineSyl2Inst

public section
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

namespace CFSG.LeanEval.Ore.B3B

theorem f2_full : ∀ idx < NH2, fOk repD2 treeQ2 NQ2 treeH2 idx = true := by
  intro idx hidx
  exact chkRange_spec (chkRange_append (by omega) (by omega) (chkRange_append (by omega) (by omega) (chkRange_append (by omega) (by omega) (chkRange_append (by omega) (by omega) (chkRange_append (by omega) (by omega) (chkRange_append (by omega) (by omega) (chkRange_append (by omega) (by omega) (chkRange_append (by omega) (by omega) (chkRange_append (by omega) (by omega) (chkRange_append (by omega) (by omega) (chkRange_append (by omega) (by omega) (chkRange_append (by omega) (by omega) (chkRange_append (by omega) (by omega) (chkRange_append (by omega) (by omega) (chkRange_append (by omega) (by omega) (chkRange_append (by omega) (by omega) (chkRange_append (by omega) (by omega) (chkRange_append (by omega) (by omega) (chkRange_append (by omega) (by omega) (chkRange_append (by omega) (by omega) (chkRange_append (by omega) (by omega) (chkRange_append (by omega) (by omega) (chkRange_append (by omega) (by omega) (chkRange_append (by omega) (by omega) (chkRange_append (by omega) (by omega) (chkRange_append (by omega) (by omega) (chkRange_append (by omega) (by omega) (chkRange_append (by omega) (by omega) (chkRange_append (by omega) (by omega) (chkRange_append (by omega) (by omega) (chkRange_append (by omega) (by omega) (chkRange_append (by omega) (by omega) (chkRange_append (by omega) (by omega) (chkRange_append (by omega) (by omega) f2_chk0 f2_chk1) f2_chk2) f2_chk3) f2_chk4) f2_chk5) f2_chk6) f2_chk7) f2_chk8) f2_chk9) f2_chk10) f2_chk11) f2_chk12) f2_chk13) f2_chk14) f2_chk15) f2_chk16) f2_chk17) f2_chk18) f2_chk19) f2_chk20) f2_chk21) f2_chk22) f2_chk23) f2_chk24) f2_chk25) f2_chk26) f2_chk27) f2_chk28) f2_chk29) f2_chk30) f2_chk31) f2_chk32) f2_chk33) f2_chk34) idx (by omega) hidx

theorem Fcls2 (hS : Nat.card S = 3317760) : ∀ a B : S, a * rep2 = rep2 * a → a * a * a = rep2 →
    B ∈ (Subgroup.closure {g : S | ∃ p ∈ gpQ2, p.2 = g} : Set S) → B ≠ 1 → B * a = a * B → B = negOne := by
  intro a B ha hcube hB hB1 hcomm
  have hle : Subgroup.closure {g : S | ∃ p ∈ gpH2, p.2 = g} ≤ Subgroup.centralizer ({rep2} : Set S) :=
    closure_le_centralizer rep2_rep gpH2_all (by decide +kernel)
  have hC : Nat.card (Subgroup.centralizer ({rep2} : Set S)) = NH2 := by
    have hc := card_S_rep2
    rw [hS] at hc
    simp only [orbN2, NH2] at hc ⊢
    omega
  have heq : Subgroup.closure {g : S | ∃ p ∈ gpH2, p.2 = g} = Subgroup.centralizer ({rep2} : Set S) :=
    Subgroup.eq_of_le_of_card_ge hle (by rw [(H2_card).1, hC])
  have haC : a ∈ Subgroup.closure {g : S | ∃ p ∈ gpH2, p.2 = g} := by
    rw [heq, Subgroup.mem_centralizer_iff]
    intro h hh; rw [Set.mem_singleton_iff] at hh; subst hh; exact ha.symm
  obtain ⟨idx, hidx, hX⟩ := (H2_card).2 a haC
  obtain ⟨j, hj, hY⟩ := (Q2_card).2 B hB
  exact fOk_sound rep2_rep hX hY hcube hcomm hB1 ⟨j, hj, rfl⟩ rfl (f2_full idx hidx)

end CFSG.LeanEval.Ore.B3B
