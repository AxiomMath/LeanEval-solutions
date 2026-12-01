module

public import LeanEval.Ore.Sporadic.HNK.Wire
public import LeanEval.Ore.Sporadic.HNK.SC15bAll
public import LeanEval.Ore.Sporadic.HNK.ST15b15cAll
public import LeanEval.Ore.Sporadic.HNK.SC19aAll
public import LeanEval.Ore.Sporadic.HNK.SC55cAll
public import LeanEval.Ore.Sporadic.HNK.ST55c5dAll

/-!
# HN: `hcent_15b`, `hcent_15c`, `hnc_15b_15c` in the exact `HND.Inputs2` statements
-/

public section

namespace CFSG.LeanEval.Ore.HNK

open CFSG.Sporadic.HNSchreier CFSG.LeanEval.Ore.HNCls CFSG.LeanEval.Ore.HND

theorem rC15b_eq : rC15b = repW ⟨34, by norm_num⟩ := by decide +kernel
theorem r1T15b15c_eq : r1T15b15c = repW ⟨35, by norm_num⟩ := by decide +kernel
theorem r2T15b15c_eq : r2T15b15c = repW ⟨34, by norm_num⟩ := by decide +kernel

theorem hcent_15b_w : Nat.card (Subgroup.centralizer {repP ⟨34, by norm_num⟩}) ≤
    cTab ⟨34, by norm_num⟩ :=
  cent_final ⟨34, by norm_num⟩ (c := 30) (by rw [cTab_data.2.2.1])
    (fun g hg => SC15b_cent facts g (by rw [rC15b_eq]; exact hg))

theorem hcent_15c_w : Nat.card (Subgroup.centralizer {repP ⟨35, by norm_num⟩}) ≤
    cTab ⟨35, by norm_num⟩ :=
  hcent_15c_of (by
    have := hcent_15b_w
    rwa [cTab_data.2.2.1] at this)

theorem hnc_15b_15c_w : ¬ IsConj (repP ⟨34, by norm_num⟩) (repP ⟨35, by norm_num⟩) :=
  noconj_final ⟨34, by norm_num⟩ ⟨35, by norm_num⟩ (fun g1 g2 h1 h2 =>
    ST15b15c_noconj facts g1 g2 (by rw [r1T15b15c_eq]; exact h1) (by rw [r2T15b15c_eq]; exact h2))

theorem rC19a_eq : rC19a = repW ⟨36, by norm_num⟩ := by decide +kernel
theorem rC55c_eq : rC55c = repW ⟨10, by norm_num⟩ := by decide +kernel

theorem hcent_19a_w : Nat.card (Subgroup.centralizer {repP ⟨36, by norm_num⟩}) ≤
    cTab ⟨36, by norm_num⟩ :=
  cent_final ⟨36, by norm_num⟩ (c := 19) (by rw [cTab_data.2.2.2.2.1])
    (fun g hg => SC19a_cent facts g (by rw [rC19a_eq]; exact hg))

theorem hcent_19b_w : Nat.card (Subgroup.centralizer {repP ⟨37, by norm_num⟩}) ≤
    cTab ⟨37, by norm_num⟩ :=
  hcent_19b_of (by
    have := hcent_19a_w
    rwa [cTab_data.2.2.2.2.1] at this)

theorem hcent_5c_w : Nat.card (Subgroup.centralizer {repP ⟨10, by norm_num⟩}) ≤
    cTab ⟨10, by norm_num⟩ :=
  cent_final ⟨10, by norm_num⟩ (c := 15000) (by rw [cTab_data.1])
    (fun g hg => SC55c_cent facts g (by rw [rC55c_eq]; exact hg))

theorem hcent_5d_w : Nat.card (Subgroup.centralizer {repP ⟨11, by norm_num⟩}) ≤
    cTab ⟨11, by norm_num⟩ :=
  hcent_5d_of (by
    have := hcent_5c_w
    rwa [cTab_data.1] at this)

theorem r1T55c5d_eq : r1T55c5d = repW ⟨11, by norm_num⟩ := by decide +kernel
theorem r2T55c5d_eq : r2T55c5d = repW ⟨10, by norm_num⟩ := by decide +kernel

theorem hnc_5c_5d_w : ¬ IsConj (repP ⟨10, by norm_num⟩) (repP ⟨11, by norm_num⟩) :=
  noconj_final ⟨10, by norm_num⟩ ⟨11, by norm_num⟩ (fun g1 g2 h1 h2 =>
    ST55c5d_noconj facts g1 g2 (by rw [r1T55c5d_eq]; exact h1) (by rw [r2T55c5d_eq]; exact h2))

end CFSG.LeanEval.Ore.HNK
