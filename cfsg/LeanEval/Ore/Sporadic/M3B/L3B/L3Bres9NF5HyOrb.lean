module

public import LeanEval.Ore.Sporadic.M3B.L3B.L3Bres9NF5HyCard
public import LeanEval.Ore.Sporadic.M3B.L3B.L3Bres9NF5HyChkO
public import LeanEval.Ore.Sporadic.M3B.L3B.L3Bres9NF5HyChkS

/-!
# `pair_cover_data`, leaf H: `|H| = 2^14·3^4·5`

Lower bound from the orbit of `v0` (`5120` vectors) times its stabilizer (`1296` elements).
-/

@[expose] public section

set_option linter.unusedSectionVars false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M

open CFSG.Monster.Generated CFSG.Monster.Existence CFSG.AGLEmbedding.Norton.MON5_7 CFSG.Open
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThreeBNF CFSG.LeanEval.Ore.M3B
open scoped Matrix
open CFSG.LeanEval.Ore.M3B.N3 (Wg Wc mm cMat cId cMat_Wg cMat_mul cMat_inj cId_ok Wg_mem)

local notation "Mat" => Matrix (Fin 12) (Fin 12) (ZMod 3)
local notation "GL12" => GL (Fin 12) (ZMod 3)

/-! ### Lower bound `|H| ≥ 5120 · 1296` (orbit of the vector `v0` times its stabilizer) -/

theorem hEl_mem_Hy (l : ℕ) (hl : l < 6) : hEl l ∈ Hy := by
  have hgens := CFSG.LeanEval.Ore.M3B.gen_mem_range
  exact mem_Hy.2 ⟨(hEl_comm l hl).symm,
    hEl_mem _ (hgens _ (by simp)) (hgens _ (by simp)) (hgens _ (by simp)) l⟩

theorem reach_O (n : ℕ) (hn : n < 5120) :
    ∃ g ∈ Hy, cMat ((g : Mat) * V0mat) = oList.getD n 0 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | h0
    · exact ⟨1, Hy.one_mem, by rw [Units.val_one, Matrix.one_mul, V0_code, otree_ok.2.1]⟩
    · obtain ⟨hl, hlab, hr⟩ := otree_ok.2.2.1 n hn h0
      obtain ⟨g, hg, hc⟩ := ih _ hl (by omega)
      refine ⟨hEl (oLab.getD n 0) * g, Hy.mul_mem (hEl_mem_Hy _ hlab) hg, ?_⟩
      rw [Units.val_mul, Matrix.mul_assoc, cMat_mul, hc, cMat_hEl _ hlab]
      exact hr.symm

/-- generators of the stabilizer `S` -/
noncomputable def stg (i : ℕ) : GL12 := Hg (stW.getD i [])

theorem stg_letters (i : ℕ) (hi : i < stW.length) : ∀ l ∈ stW.getD i [], l < 6 := by
  apply stW_letters
  rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem _

theorem stg_mem_Hy (i : ℕ) (hi : i < stW.length) : stg i ∈ Hy := by
  have hgens := CFSG.LeanEval.Ore.M3B.gen_mem_range
  exact mem_Hy.2 ⟨(Hg_comm _ (stg_letters i hi)).symm,
    Hg_mem _ (hgens _ (by simp)) (hgens _ (by simp)) (hgens _ (by simp)) _⟩

theorem stg_fix (i : ℕ) (hi : i < stW.length) : (stg i : Mat) * V0mat = V0mat := by
  apply cMat_inj
  rw [cMat_mul, stg, cMat_Hg _ (stg_letters i hi), V0_code]
  exact stW_fix _ (by rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem _)

theorem reach_S (n : ℕ) (hn : n < 1296) :
    ∃ s ∈ Hy, cMat (s : Mat) = sList.getD n 0 ∧ (s : Mat) * V0mat = V0mat := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | h0
    · exact ⟨1, Hy.one_mem, by rw [Units.val_one, cId_ok, stree_ok.2.1], by
        rw [Units.val_one, Matrix.one_mul]⟩
    · obtain ⟨hl, hlab, hr⟩ := stree_ok.2.2.1 n hn h0
      obtain ⟨s, hs, hc, hf⟩ := ih _ hl (by omega)
      refine ⟨s * stg (sLab.getD n 0), Hy.mul_mem hs (stg_mem_Hy _ hlab), ?_, ?_⟩
      · rw [Units.val_mul, cMat_mul, hc, stg, cMat_Hg _ (stg_letters _ hlab)]
        exact hr.symm
      · rw [Units.val_mul, Matrix.mul_assoc, stg_fix _ hlab, hf]

/-- **Lower bound** `|H| ≥ 2^14·3^4·5` (`= 5120 · 1296`; GAP: `|H| = 6635520`).  Needed only to
know that a subgroup of order `81` is a Sylow `3`-subgroup of `H`. -/
theorem card_Hy_ge : 2 ^ 14 * 3 ^ 4 * 5 ≤ Nat.card Hy := by
  choose! G hG hGc using reach_O
  choose! S hS hSc hSf using reach_S
  let f : Fin 5120 × Fin 1296 → Hy := fun p => ⟨G p.1 * S p.2, Hy.mul_mem (hG _ p.1.2) (hS _ p.2.2)⟩
  have hinj : Function.Injective f := by
    rintro ⟨i, k⟩ ⟨j, l⟩ h
    have h1 : G i * S k = G j * S l := congrArg Subtype.val h
    have h2 : oList.getD i 0 = oList.getD j 0 := by
      rw [← hGc i i.2, ← hGc j j.2]
      have := congrArg (fun u : GL12 => (u : Mat) * V0mat) h1
      simp only [Units.val_mul, Matrix.mul_assoc, hSf k k.2, hSf l l.2] at this
      rw [this]
    have hlen : oList.length = 5120 := otree_ok.1
    have hi : (i : ℕ) < oList.length := by omega
    have hj : (j : ℕ) < oList.length := by omega
    rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj] at h2
    have hij : i = j := Fin.ext ((otree_ok.2.2.2.getElem_inj_iff (hi := hi) (hj := hj)).1 h2)
    subst hij
    have h3 : S k = S l := mul_left_cancel h1
    have h4 : sList.getD k 0 = sList.getD l 0 := by rw [← hSc k k.2, ← hSc l l.2, h3]
    have hlen : sList.length = 1296 := stree_ok.1
    have hk : (k : ℕ) < sList.length := by omega
    have hl : (l : ℕ) < sList.length := by omega
    rw [List.getD_eq_getElem _ _ hk, List.getD_eq_getElem _ _ hl] at h4
    rw [Fin.ext ((stree_ok.2.2.2.getElem_inj_iff (hi := hk) (hj := hl)).1 h4)]
  have := Nat.card_le_card_of_injective _ hinj
  simpa using this

theorem card_Hy_factorization : (Nat.card Hy).factorization 3 = 4 := by
  have h : Nat.card Hy = 2 ^ 14 * 3 ^ 4 * 5 := le_antisymm card_Hy_le card_Hy_ge
  rw [h, Nat.factorization_mul (by norm_num) (by norm_num),
    Nat.factorization_mul (by norm_num) (by norm_num), Finsupp.add_apply, Finsupp.add_apply,
    Nat.Prime.factorization_pow Nat.prime_two, Nat.Prime.factorization_pow Nat.prime_three,
    Nat.Prime.factorization Nat.prime_five]
  simp

end CFSG.LeanEval.Ore.M
