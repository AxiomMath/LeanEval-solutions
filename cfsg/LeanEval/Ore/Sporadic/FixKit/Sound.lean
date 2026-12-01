module

public import LeanEval.Ore.Sporadic.FixKit.Fix
public import Mathlib.Algebra.BigOperators.Intervals

public section

/-! # FixKit soundness

The main statements: `fixOKK_sound` and `fixOKP_sound` say that if the Boolean check `fixOKK`/`fixOKP`
succeeds for a word `w` in letters realised by Beneš networks `L l` of the permutations `σ l` of
`Fin n`, then `w` (as a product of permutations) has exactly `F` fixed points.  Padding points
`n ≤ q < 2^k` are fixed and excluded (`card_fix_eq`).  `net_sound`/`net_good` turn the table check
`netChkK` into the hypotheses `Good ∧ netPerm = σ`, and `netRev_sound` supplies inverse letters.
-/

namespace FixKit

open CFSG.KC CFSG.KC.MonsterConv.Perm CFSG.KC.Benes CFSG.KC.YModel
  CFSG.KC.YModel.Sem CFSG.KC.YModel.Sch Finset

theorem card_fix_eq {k n : Nat} (hn : n ≤ 2 ^ k) {Ns : List Nat} (hg : ∀ N ∈ Ns, Good k n N) :
    #((range (2 ^ k)).filter fun p => compN k Ns p = p) =
      Nat.card {x : Fin n // (Ns.map (netPerm k n)).prod x = x} + (2 ^ k - n) := by
  have hc : Nat.card {x : Fin n // (Ns.map (netPerm k n)).prod x = x} =
      ∑ i ∈ range n, if compN k Ns i = i then 1 else 0 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter,
      ← Fin.sum_univ_eq_sum_range (fun i => if compN k Ns i = i then 1 else 0)]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := prod_apply Ns hg i
    simp only [Fin.ext_iff, this]
  rw [hc, Finset.card_filter, ← Finset.sum_range_add_sum_Ico _ hn]
  refine congrArg (_ + ·) ?_
  rw [Finset.sum_congr rfl (g := fun _ => 1)]
  · simp
  · intro p hp
    rw [Finset.mem_Ico] at hp
    rw [if_pos (compN_fix Ns hg p hp.1 hp.2)]

theorem prod_letters {k n m : Nat} (σ : Nat → Equiv.Perm (Fin n)) (L : Nat → Nat)
    (hL : ∀ l < m, netPerm k n (L l) = σ l) {w : List Nat} (hw : ∀ l ∈ w, l < m) :
    ((w.map L).map (netPerm k n)).prod = (w.map σ).prod := by
  induction w with
  | nil => rfl
  | cons l w ih =>
    simp only [List.map_cons, List.prod_cons]
    rw [ih (fun l' hl' => hw l' (List.mem_cons_of_mem _ hl')), hL l (hw l List.mem_cons_self)]

private theorem fix_card_of {k n m : Nat} (hn : n ≤ 2 ^ k) (σ : Nat → Equiv.Perm (Fin n))
    (L : Nat → Nat) (hL : ∀ l < m, Good k n (L l) ∧ netPerm k n (L l) = σ l)
    {w : List Nat} {F : Nat} (hw : ∀ l ∈ w, l < m)
    (hc : #((range (2 ^ k)).filter fun p => compN k (w.map L) p = p) = F + (2 ^ k - n)) :
    Nat.card {x : Fin n // (w.map σ).prod x = x} = F := by
  have hg : ∀ N ∈ w.map L, Good k n N := by
    intro N hN
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hN
    exact (hL l (hw l hl)).1
  rw [card_fix_eq hn hg, prod_letters σ L (fun l hl => (hL l hl).2) hw] at hc
  exact Nat.add_right_cancel hc

/-- **FixKit soundness** (all planes at once). `L l` is a net for the permutation `σ l` of `Fin n`
(`Good k n (L l)` and `netPerm k n (L l) = σ l`). -/
theorem fixOKK_sound {k n m : Nat} (hn : n ≤ 2 ^ k) (hpop : PopOK k) (σ : Nat → Equiv.Perm (Fin n))
    (L : Nat → Nat) (hL : ∀ l < m, Good k n (L l) ∧ netPerm k n (L l) = σ l) {w : List Nat}
    {F : Nat} (h : fixOKK k n L m w F = true) :
    Nat.card {x : Fin n // (w.map σ).prod x = x} = F := by
  unfold fixOKK at h
  simp only [Bool.and_eq_true, List.all_eq_true, Nat.blt_eq] at h
  obtain ⟨hw, hp⟩ := h
  have hv : ∀ N ∈ w.map L, StagesValid k N := by
    intro N hN
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hN
    exact (hL l (hw l hl)).1.2.1
  refine fix_card_of hn σ L hL hw ?_
  have e := Nat.eq_of_beq_eq_true hp
  rw [count_fixSetK hpop hv, shl1] at e
  exact e

/-- **FixKit soundness**, one identity plane at a time (memory `1/k`). -/
theorem fixOKP_sound {k n m : Nat} (hn : n ≤ 2 ^ k) (hpop : PopOK k) (σ : Nat → Equiv.Perm (Fin n))
    (L : Nat → Nat) (hL : ∀ l < m, Good k n (L l) ∧ netPerm k n (L l) = σ l) {w : List Nat}
    {F : Nat} (h : fixOKP k n L m w F = true) :
    Nat.card {x : Fin n // (w.map σ).prod x = x} = F := by
  unfold fixOKP at h
  simp only [Bool.and_eq_true, List.all_eq_true, Nat.blt_eq] at h
  obtain ⟨hw, hp⟩ := h
  have hv : ∀ N ∈ w.map L, StagesValid k N := by
    intro N hN
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hN
    exact (hL l (hw l hl)).1.2.1
  refine fix_card_of hn σ L hL hw ?_
  have e := Nat.eq_of_beq_eq_true hp
  rw [count_fixSetP hpop hv, shl1] at e
  exact e

/-- A net checked against column `c` of the table realises the permutation `σ`. -/
theorem net_sound {k n rec raw c N : Nat} (hrec : 0 < rec) (hn : n ≤ 2 ^ k) (σ : Equiv.Perm (Fin n))
    (T : Nat → Nat) (hσ : ∀ i : Fin n, (σ i : Nat) = T i)
    (hT : ∀ r < n, T r < n ∧ ∀ b < k, raw.testBit (rec * r + (32 * c + b)) = (T r).testBit b)
    (hz : ∀ r, n ≤ r → r < 2 ^ k → ∀ b < k, raw.testBit (rec * r + (32 * c + b)) = false)
    (h : netChkK k n rec raw c N = true) : Good k n N ∧ netPerm k n N = σ := by
  unfold netChkK at h
  obtain ⟨hv, he⟩ := andB_eq h
  have hv' := stagesValid_of_netValid hv
  have he' := Nat.eq_of_beq_eq_true he
  rw [shl1] at he'
  obtain ⟨hg, hb⟩ := good_of_colK hrec hn hv' he' hT hz
  refine ⟨hg, ?_⟩
  ext i
  rw [netPerm_apply hg, hb i i.isLt, hσ]

/-- Inverse letters come for free. -/
theorem netRev_sound {k n N : Nat} {σ : Equiv.Perm (Fin n)} (h : Good k n N ∧ netPerm k n N = σ) :
    Good k n (netRev k N) ∧ netPerm k n (netRev k N) = σ⁻¹ :=
  ⟨h.1.netRev, by rw [netPerm_netRev h.1, h.2]⟩


/-- A checked net, raw-table form: `Good`, and its permutation is the low `k` bits of the table entries. -/
theorem net_good {k n rec raw c N : Nat} (hrec : 0 < rec) (hn : n ≤ 2 ^ k)
    (hz : ∀ r, n ≤ r → r < 2 ^ k → ∀ b < k, raw.testBit (rec * r + (32 * c + b)) = false)
    (h : netChkK k n rec raw c N = true) :
    Good k n N ∧ ∀ r < n, benesPerm k N r = (raw >>> (rec * r + 32 * c)) % 2 ^ k := by
  unfold netChkK at h
  obtain ⟨hv, he⟩ := andB_eq h
  have he' := Nat.eq_of_beq_eq_true he
  rw [shl1] at he'
  exact good_of_colK' hrec hn (stagesValid_of_netValid hv) he' hz

end FixKit
