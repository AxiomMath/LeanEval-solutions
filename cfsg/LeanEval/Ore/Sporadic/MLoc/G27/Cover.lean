module

public import LeanEval.Ore.Sporadic.MLoc.G27.NSylow
public import LeanEval.Ore.Sporadic.MLoc.G27.Syl9Data
public import LeanEval.Ore.Sporadic.MLoc.G27.Orbit
public import LeanEval.Ore.Sporadic.MLoc.G27.Words

/-!
# H_27b: every element of order 27 of `Gmat` is inverted by an element of `Gmat`, hence a commutator

Assumes the two Monster identities `idPow`, `idRel` (hypotheses `hid1`, `hid2`).
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M.G27

open scoped Pointwise
open CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThreeBNF
open CFSG.AGLEmbedding.Norton.MON5_7 CFSG.Monster.Generated CFSG.Monster.AxisCount
  CFSG.YGroups.Y443 CFSG.YGroups.Y443Native

open _root_.Timmesfeld.M3B (WT)

@[expose] def wtOfList : List ℕ → WT
  | [] => .pow (.gen 0) 0
  | a :: l => l.foldl (fun t b => .mul t (.gen b)) (.gen a)

theorem wordG_mem : ∀ l : List ℕ, wordG l ∈ tbL
  | [] => by simp [wordG]
  | a :: l => by
    rw [wordG]
    exact tbL.mul_mem (tbL_mem_letter a) (wordG_mem l)

theorem hG_mem : hG ∈ tbL := wordG_mem hList

@[expose] noncomputable def hEl : tbL := ⟨hG, hG_mem⟩

theorem evalG_wtOfList_aux (t : WT) (l : List ℕ) :
    evalG letterG (l.foldl (fun t b => .mul t (.gen b)) t) = evalG letterG t * wordG l := by
  induction l generalizing t with
  | nil => simp [wordG]
  | cons b l ih =>
    rw [List.foldl_cons, ih, evalG, wordG, evalG]
    group

theorem evalG_wtOfList (l : List ℕ) : evalG letterG (wtOfList l) = wordG l := by
  cases l with
  | nil => simp [wtOfList, evalG, wordG]
  | cons a l => rw [wtOfList, evalG_wtOfList_aux, evalG, wordG]

theorem slpWT_hProg : CFSG.KC.M3BF.slpWT CFSG.KC.M3BS.hProg = wtOfList hList := by
  rfl

theorem eval_slp_h : evalG letterG (CFSG.KC.M3BF.slpWT CFSG.KC.M3BS.hProg) = hG := by
  rw [slpWT_hProg, evalG_wtOfList]; rfl

theorem orderOf_hG (hI1 : hG ^ 9 = tbw ^ 2) : orderOf hG = 27 := by
  have hw3 : orderOf tbw = 3 := orderOf_tbw
  have h27 : hG ^ 27 = 1 := by
    have : hG ^ 27 = (hG ^ 9) ^ 3 := by rw [← pow_mul]
    rw [this, hI1, ← pow_mul, show 2 * 3 = 3 * 2 from rfl, pow_mul, tbw_pow_three, one_pow]
  have h9 : hG ^ 9 ≠ 1 := by
    rw [hI1]
    intro h
    have := orderOf_dvd_of_pow_eq_one h
    rw [hw3] at this
    omega
  obtain ⟨j, hj, hjo⟩ := (Nat.dvd_prime_pow Nat.prime_three).1
    (show orderOf hG ∣ 3 ^ 3 from by simpa using orderOf_dvd_of_pow_eq_one h27)
  have : j = 3 := by
    by_contra hne
    have hj2 : j ≤ 2 := by omega
    apply h9
    apply orderOf_dvd_iff_pow_eq_one.1
    rw [hjo]
    exact (Nat.pow_dvd_pow 3 hj2).trans (by norm_num)
  rw [hjo, this]; norm_num

theorem hEl_order (hI1 : hG ^ 9 = tbw ^ 2) : orderOf hEl = 27 := by
  rw [← orderOf_hG hI1]
  exact (Subgroup.orderOf_coe hEl).symm

end CFSG.LeanEval.Ore.M.G27
