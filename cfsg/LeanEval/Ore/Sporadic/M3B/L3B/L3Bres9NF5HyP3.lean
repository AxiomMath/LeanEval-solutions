module

public import LeanEval.Ore.Sporadic.M3B.L3B.L3Bres9NF5HyOrb
public import LeanEval.Ore.Sporadic.M3B.L3B.L3Bres9NF5HyChkT

/-!
# `pair_cover_data`, leaf H: the Sylow `3`-subgroup `P3` of `H`, of order `81`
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

/-- generators of `P3` -/
noncomputable def sg (i : ℕ) : GL12 := Hg (sgW.getD i [])

/-- the explicit Sylow `3`-subgroup -/
noncomputable def P3 : Subgroup GL12 := Subgroup.closure {x | ∃ i < sgW.length, x = sg i}

theorem csL_getD (i : ℕ) (hi : i < sgW.length) : csL.getD i 0 = Hc (sgW.getD i []) := by
  unfold csL
  rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map,
    List.getD_eq_getElem _ _ hi]

theorem cMat_sg (i : ℕ) (hi : i < sgW.length) : cMat ((sg i : GL12) : Mat) = csL.getD i 0 := by
  have hw : ∀ l ∈ sgW.getD i [], l < 6 := by
    apply sgW_letters
    rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem _
  rw [sg, cMat_Hg _ hw, csL_getD i hi]

theorem sg_mem_P3 (i : ℕ) (hi : i < sgW.length) : sg i ∈ P3 :=
  Subgroup.subset_closure ⟨i, hi, rfl⟩

theorem P3_le_Hy : P3 ≤ Hy := by
  have hgens := CFSG.LeanEval.Ore.M3B.gen_mem_range
  have h1 : gen1 ∈ rhoH0.range := hgens _ (by simp)
  have h2 : gen2 ∈ rhoH0.range := hgens _ (by simp)
  have h3 : gen3 ∈ rhoH0.range := hgens _ (by simp)
  apply (Subgroup.closure_le Hy).2
  rintro x ⟨i, hi, rfl⟩
  have hw : ∀ l ∈ sgW.getD i [], l < 6 := by
    apply sgW_letters
    rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem _
  exact mem_Hy.2 ⟨(Hg_comm _ hw).symm, Hg_mem _ h1 h2 h3 _⟩

theorem reach_P3 (n : ℕ) (hn : n < 81) : ∃ A ∈ P3, cMat (A : Mat) = tList.getD n 0 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | h0
    · exact ⟨1, P3.one_mem, by rw [Units.val_one, cId_ok, tree_ok.2.1]⟩
    · obtain ⟨hl, hlab, hr⟩ := tree_ok.2.2.1 n hn h0
      have hlt : tPar.getD n 0 < 81 := by omega
      obtain ⟨A, hA, hc⟩ := ih _ hl hlt
      refine ⟨A * sg (tLab.getD n 0), P3.mul_mem hA (sg_mem_P3 _ hlab), ?_⟩
      rw [Units.val_mul, cMat_mul, hc, cMat_sg _ hlab]
      exact hr.symm

theorem card_P3_ge : 81 ≤ Nat.card P3 := by
  choose! A hA hc using reach_P3
  have hinj : Function.Injective (fun i : Fin 81 => (⟨A i, hA i i.2⟩ : P3)) := by
    intro a b hab
    have h1 : A a = A b := congrArg Subtype.val hab
    have h2 : tList.getD a 0 = tList.getD b 0 := by
      rw [← hc a a.2, ← hc b b.2, h1]
    have hlen : tList.length = 81 := tree_ok.1
    have ha : (a : ℕ) < tList.length := by omega
    have hb : (b : ℕ) < tList.length := by omega
    rw [List.getD_eq_getElem _ _ ha, List.getD_eq_getElem _ _ hb] at h2
    exact Fin.ext (((tree_ok.2.2.2.1).getElem_inj_iff (hi := ha) (hj := hb)).1 h2)
  have := Nat.card_le_card_of_injective _ hinj
  simpa using this

theorem mem_elt_of_mem_P3 (x : GL12) (hx : x ∈ P3) : ∃ n < 81, cMat (x : Mat) = tList.getD n 0 := by
  have key : ∀ y ∈ P3, ∀ x : GL12, (∃ n < 81, cMat (x : Mat) = tList.getD n 0) →
      ∃ n < 81, cMat ((x * y : GL12) : Mat) = tList.getD n 0 := by
    intro y hy
    induction hy using Subgroup.closure_induction with
    | mem y hy =>
      rintro x ⟨n, hn, hxn⟩
      obtain ⟨i, hi, rfl⟩ := hy
      obtain ⟨hm, he⟩ := tree_ok.2.2.2.2 n hn i hi
      exact ⟨_, hm, by rw [Units.val_mul, cMat_mul, hxn, cMat_sg i hi, he]⟩
    | one => intro x hx; simpa using hx
    | mul a b _ _ ha hb =>
      intro x hx
      rw [← mul_assoc]; exact hb _ (ha x hx)
    | inv a _ ha =>
      intro x hx
      have hpow : ∀ k : ℕ, ∀ x : GL12, (∃ n < 81, cMat (x : Mat) = tList.getD n 0) →
          ∃ n < 81, cMat ((x * a ^ k : GL12) : Mat) = tList.getD n 0 := by
        intro k
        induction k with
        | zero => intro x hx; simpa using hx
        | succ k ih => intro x hx; rw [pow_succ, ← mul_assoc]; exact ha _ (ih x hx)
      have hord : 0 < orderOf a := orderOf_pos a
      have : a⁻¹ = a ^ (orderOf a - 1) := by
        rw [inv_eq_iff_mul_eq_one, ← pow_succ', Nat.sub_add_cancel hord, pow_orderOf_eq_one]
      rw [this]; exact hpow _ x hx
  have := key x hx 1 ⟨0, by norm_num, by rw [Units.val_one, cId_ok, tree_ok.2.1]⟩
  simpa using this

theorem card_P3 : Nat.card P3 = 81 := by
  refine le_antisymm ?_ card_P3_ge
  choose! f hf hfc using fun x : P3 => mem_elt_of_mem_P3 x.1 x.2
  have hinj : Function.Injective (fun x : P3 => (⟨f x, hf x⟩ : Fin 81)) := by
    intro a b hab
    have h : f a = f b := congrArg Fin.val hab
    have : cMat (a.1 : Mat) = cMat (b.1 : Mat) := by rw [hfc a, hfc b, h]
    exact Subtype.ext (Units.ext (cMat_inj this))
  have := Nat.card_le_card_of_injective _ hinj
  simpa using this

end CFSG.LeanEval.Ore.M
