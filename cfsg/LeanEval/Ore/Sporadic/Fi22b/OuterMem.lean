module

public import LeanEval.Ore.Sporadic.Fi22b.OuterNc
public import LeanEval.Ore.Sporadic.Fi22b.OuterCent

/-!
# Fi22:2: the outer representatives lie in `fi22R \ fi22P`

A word with an odd number of letters `U` represents an element of `fi22R` outside `fi22P`
(`fi22P` is normal of index 2 in `fi22R`, and `U ∉ fi22P`).
-/

public section

namespace CFSG.LeanEval.Ore.Fi22S

open CFSG.Monster.B.Fischer

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

theorem xlt_memR (j : ℕ) : xlt j ∈ fi22R := by
  unfold xlt
  split
  · exact fi22U_mem_R
  · exact fi22P_le_R (lt_mem _)

/-- Letters as elements of `fi22R`. -/
@[expose] noncomputable def xltR (j : ℕ) : ↥fi22R := ⟨xlt j, xlt_memR j⟩

theorem foldR (W : List ℕ) (a : ↥fi22R) :
    ((W.foldl (fun acc j => acc * xltR j) a : ↥fi22R) : P) =
      W.foldl (fun acc j => acc * xlt j) (a : P) := by
  induction W generalizing a with
  | nil => rfl
  | cons j W ih => exact ih (a * xltR j)

theorem repXP_memR (W : List ℕ) : repXP W ∈ fi22R := by
  have := foldR W 1
  unfold repXP
  rw [← show ((1 : ↥fi22R) : P) = 1 from rfl, ← this]
  exact (W.foldl (fun acc j => acc * xltR j) 1).2

theorem xr_mem_R (k : ℕ) : xr k ∈ fi22R := repXP_memR _

theorem repXP_notmemP {W : List ℕ} (hW : W.count 0 % 2 = 1) : repXP W ∉ fi22P := by
  haveI : (fi22P.subgroupOf fi22R).Normal := fi22R_semidirect.1
  let q := QuotientGroup.mk' (fi22P.subgroupOf fi22R)
  have hmemq : ∀ x : ↥fi22R, q x = 1 ↔ (x : P) ∈ fi22P := fun x => by
    rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]
  have hg1 : q (xltR 0) ≠ 1 := by
    rw [Ne, hmemq]
    show ¬ xlt 0 ∈ fi22P
    simpa [xlt] using fi22U_not_mem
  have hcard := card_quot_fi22R
  have hg2 : q (xltR 0) ^ 2 = 1 := by
    have hd : orderOf (q (xltR 0)) ∣ 2 := hcard ▸ orderOf_dvd_natCard _
    rcases (Nat.dvd_prime Nat.prime_two).1 hd with h | h
    · exact absurd (orderOf_eq_one_iff.1 h) hg1
    · rw [← h]; exact pow_orderOf_eq_one _
  have hfold : ∀ (W : List ℕ) (a : ↥fi22R),
      q (W.foldl (fun acc j => acc * xltR j) a) = q a * q (xltR 0) ^ W.count 0 := by
    intro W
    induction W with
    | nil => intro a; simp
    | cons j W ih =>
      intro a
      rw [List.foldl_cons, ih, map_mul, List.count_cons]
      by_cases hj : j = 0
      · subst hj
        simp [pow_succ, mul_assoc]
        exact (Commute.self_pow _ _).eq
      · have : q (xltR j) = 1 := by
          rw [hmemq]; show xlt j ∈ fi22P
          unfold xlt; rw [if_neg hj]; exact lt_mem _
        simp [hj, this]
  intro hP
  have h1 : q (W.foldl (fun acc j => acc * xltR j) 1) = 1 := by
    rw [hmemq, foldR]
    simpa [repXP] using hP
  rw [hfold, map_one, one_mul] at h1
  have h3 : q (xltR 0) ^ W.count 0 = q (xltR 0) := by
    obtain ⟨m, hm⟩ : ∃ m, W.count 0 = 2 * m + 1 := ⟨W.count 0 / 2, by omega⟩
    rw [hm, pow_succ, pow_mul, hg2, one_pow, one_mul]
  exact hg1 (h3 ▸ h1)

end CFSG.LeanEval.Ore.Fi22S
