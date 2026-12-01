module

public import LeanEval.Ore.Sporadic.Fi24Big.Tab
public import LeanEval.Ore.Sporadic.Fi24Big.Chk.Letters
public import LeanEval.Ore.Sporadic.Fi24Big.Chk.C0_0
public import LeanEval.Ore.Sporadic.Fi24Big.Chk.C0_1
public import LeanEval.Ore.Sporadic.Fi24Big.Chk.C0_2
public import LeanEval.Ore.Sporadic.Fi24Big.Chk.C0_3
public import LeanEval.Ore.Sporadic.Fi24Big.Chk.C0_4
public import LeanEval.Ore.Sporadic.Fi24Big.Chk.C0_5
public import LeanEval.Ore.Sporadic.Fi24Big.Chk.C0_6
public import LeanEval.Ore.Sporadic.Fi24Big.Chk.C0_7
public import LeanEval.Ore.Sporadic.Fi24Big.Chk.C0_8
public import LeanEval.Ore.Sporadic.Fi24Big.Chk.C0_9
public import LeanEval.Ore.Sporadic.Fi24Big.Chk.C0_10
public import LeanEval.Ore.Sporadic.Fi24Big.Chk.C0_11
public import LeanEval.Ore.Sporadic.Fi24Big.Chk.C0_12
public import LeanEval.Ore.Sporadic.Fi24Big.Chk.C0_13
public import LeanEval.Ore.Sporadic.Fi24Big.Chk.C0_14
public import LeanEval.Ore.Sporadic.Fi24Big.Chk.C0_15
public import LeanEval.Ore.Sporadic.Fi24Big.Chk.C1_0
public import LeanEval.Ore.Sporadic.Fi24Big.Chk.C1_1
public import LeanEval.Ore.Sporadic.Fi24Big.Chk.C1_2
public import LeanEval.Ore.Sporadic.Fi24Big.Chk.C1_3
public import LeanEval.Ore.Sporadic.Fi24Big.Chk.C1_4
public import LeanEval.Ore.Sporadic.Fi24Big.Chk.C1_5
public import LeanEval.Ore.Sporadic.Fi24Big.Chk.C1_6
public import LeanEval.Ore.Sporadic.Fi24Big.Chk.C1_7
public import LeanEval.Ore.Sporadic.Fi24Big.Chk.C1_8
public import LeanEval.Ore.Sporadic.Fi24Big.Chk.C1_9
public import LeanEval.Ore.Sporadic.Fi24Big.Chk.C1_10
public import LeanEval.Ore.Sporadic.Fi24Big.Chk.C1_11
public import LeanEval.Ore.Sporadic.Fi24Big.Chk.C1_12
public import LeanEval.Ore.Sporadic.Fi24Big.Chk.C1_13
public import LeanEval.Ore.Sporadic.Fi24Big.Chk.C2_0
public import LeanEval.Ore.Sporadic.Fi24Big.Chk.C2_1
public import LeanEval.Ore.Sporadic.Fi24Big.Chk.C2_2
public import LeanEval.Ore.Sporadic.Fi24Big.Chk.C2_3
public import LeanEval.Ore.Sporadic.Fi24Big.Chk.C2_4
public import LeanEval.Ore.Sporadic.Fi24Big.Chk.C2_5
public import LeanEval.Ore.Sporadic.Fi24Big.Chk.C2_6
public import LeanEval.Ore.Sporadic.Fi24Big.Chk.C2_7
public import LeanEval.Ore.Sporadic.Fi24Big.Chk.C2_8
public import LeanEval.Ore.Sporadic.Fi24Big.Chk.C2_9
public import LeanEval.Ore.Sporadic.Fi24Big.Chk.C2_10
public import LeanEval.Ore.Sporadic.Fi24Big.Chk.C3_0
public import LeanEval.Ore.Sporadic.Fi24Big.Chk.C3_1
public import LeanEval.Ore.Sporadic.Fi24Big.Chk.C3_2
public import LeanEval.Ore.Sporadic.Fi24Big.Chk.C3_3
public import LeanEval.Ore.Sporadic.Fi24Big.Chk.C3_4
public import LeanEval.Ore.Sporadic.Fi24Big.Chk.C4_0
public import LeanEval.Ore.Sporadic.Fi24Big.Chk.C5_0

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.KC.Enum

theorem node_of_chunk {i lo len k : Nat} (h : chkRange i lo len = true) (h1 : lo ≤ k)
    (h2 : k < lo + len) : chkNode i k = true := by
  have := allN_true h (k - lo) (by omega)
  have e : Nat.add lo (k - lo) = k := by show lo + (k - lo) = k; omega
  rw [e] at this
  exact this

theorem level_0 : ∀ k < 306936, chkNode 0 k = true := by
  intro k hk
  have : (k < 20000) ∨ (20000 ≤ k ∧ k < 40000) ∨ (40000 ≤ k ∧ k < 60000) ∨ (60000 ≤ k ∧ k < 80000) ∨ (80000 ≤ k ∧ k < 100000) ∨ (100000 ≤ k ∧ k < 120000) ∨ (120000 ≤ k ∧ k < 140000) ∨ (140000 ≤ k ∧ k < 160000) ∨ (160000 ≤ k ∧ k < 180000) ∨ (180000 ≤ k ∧ k < 200000) ∨ (200000 ≤ k ∧ k < 220000) ∨ (220000 ≤ k ∧ k < 240000) ∨ (240000 ≤ k ∧ k < 260000) ∨ (260000 ≤ k ∧ k < 280000) ∨ (280000 ≤ k ∧ k < 300000) ∨ (300000 ≤ k ∧ k < 306936) := by omega
  rcases this with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact node_of_chunk chk_0_0 (by omega) (by omega)
  · exact node_of_chunk chk_0_1 (by omega) (by omega)
  · exact node_of_chunk chk_0_2 (by omega) (by omega)
  · exact node_of_chunk chk_0_3 (by omega) (by omega)
  · exact node_of_chunk chk_0_4 (by omega) (by omega)
  · exact node_of_chunk chk_0_5 (by omega) (by omega)
  · exact node_of_chunk chk_0_6 (by omega) (by omega)
  · exact node_of_chunk chk_0_7 (by omega) (by omega)
  · exact node_of_chunk chk_0_8 (by omega) (by omega)
  · exact node_of_chunk chk_0_9 (by omega) (by omega)
  · exact node_of_chunk chk_0_10 (by omega) (by omega)
  · exact node_of_chunk chk_0_11 (by omega) (by omega)
  · exact node_of_chunk chk_0_12 (by omega) (by omega)
  · exact node_of_chunk chk_0_13 (by omega) (by omega)
  · exact node_of_chunk chk_0_14 (by omega) (by omega)
  · exact node_of_chunk chk_0_15 (by omega) (by omega)

theorem level_1 : ∀ k < 275264, chkNode 1 k = true := by
  intro k hk
  have : (k < 20000) ∨ (20000 ≤ k ∧ k < 40000) ∨ (40000 ≤ k ∧ k < 60000) ∨ (60000 ≤ k ∧ k < 80000) ∨ (80000 ≤ k ∧ k < 100000) ∨ (100000 ≤ k ∧ k < 120000) ∨ (120000 ≤ k ∧ k < 140000) ∨ (140000 ≤ k ∧ k < 160000) ∨ (160000 ≤ k ∧ k < 180000) ∨ (180000 ≤ k ∧ k < 200000) ∨ (200000 ≤ k ∧ k < 220000) ∨ (220000 ≤ k ∧ k < 240000) ∨ (240000 ≤ k ∧ k < 260000) ∨ (260000 ≤ k ∧ k < 275264) := by omega
  rcases this with h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact node_of_chunk chk_1_0 (by omega) (by omega)
  · exact node_of_chunk chk_1_1 (by omega) (by omega)
  · exact node_of_chunk chk_1_2 (by omega) (by omega)
  · exact node_of_chunk chk_1_3 (by omega) (by omega)
  · exact node_of_chunk chk_1_4 (by omega) (by omega)
  · exact node_of_chunk chk_1_5 (by omega) (by omega)
  · exact node_of_chunk chk_1_6 (by omega) (by omega)
  · exact node_of_chunk chk_1_7 (by omega) (by omega)
  · exact node_of_chunk chk_1_8 (by omega) (by omega)
  · exact node_of_chunk chk_1_9 (by omega) (by omega)
  · exact node_of_chunk chk_1_10 (by omega) (by omega)
  · exact node_of_chunk chk_1_11 (by omega) (by omega)
  · exact node_of_chunk chk_1_12 (by omega) (by omega)
  · exact node_of_chunk chk_1_13 (by omega) (by omega)

theorem level_2 : ∀ k < 218400, chkNode 2 k = true := by
  intro k hk
  have : (k < 20000) ∨ (20000 ≤ k ∧ k < 40000) ∨ (40000 ≤ k ∧ k < 60000) ∨ (60000 ≤ k ∧ k < 80000) ∨ (80000 ≤ k ∧ k < 100000) ∨ (100000 ≤ k ∧ k < 120000) ∨ (120000 ≤ k ∧ k < 140000) ∨ (140000 ≤ k ∧ k < 160000) ∨ (160000 ≤ k ∧ k < 180000) ∨ (180000 ≤ k ∧ k < 200000) ∨ (200000 ≤ k ∧ k < 218400) := by omega
  rcases this with h | h | h | h | h | h | h | h | h | h | h
  · exact node_of_chunk chk_2_0 (by omega) (by omega)
  · exact node_of_chunk chk_2_1 (by omega) (by omega)
  · exact node_of_chunk chk_2_2 (by omega) (by omega)
  · exact node_of_chunk chk_2_3 (by omega) (by omega)
  · exact node_of_chunk chk_2_4 (by omega) (by omega)
  · exact node_of_chunk chk_2_5 (by omega) (by omega)
  · exact node_of_chunk chk_2_6 (by omega) (by omega)
  · exact node_of_chunk chk_2_7 (by omega) (by omega)
  · exact node_of_chunk chk_2_8 (by omega) (by omega)
  · exact node_of_chunk chk_2_9 (by omega) (by omega)
  · exact node_of_chunk chk_2_10 (by omega) (by omega)

theorem level_3 : ∀ k < 93312, chkNode 3 k = true := by
  intro k hk
  have : (k < 20000) ∨ (20000 ≤ k ∧ k < 40000) ∨ (40000 ≤ k ∧ k < 60000) ∨ (60000 ≤ k ∧ k < 80000) ∨ (80000 ≤ k ∧ k < 93312) := by omega
  rcases this with h | h | h | h | h
  · exact node_of_chunk chk_3_0 (by omega) (by omega)
  · exact node_of_chunk chk_3_1 (by omega) (by omega)
  · exact node_of_chunk chk_3_2 (by omega) (by omega)
  · exact node_of_chunk chk_3_3 (by omega) (by omega)
  · exact node_of_chunk chk_3_4 (by omega) (by omega)

theorem level_4 : ∀ k < 243, chkNode 4 k = true := by
  intro k hk
  have : (k < 243) := by omega
  rcases this with h
  · exact node_of_chunk chk_4_0 (by omega) (by omega)

theorem level_5 : ∀ k < 3, chkNode 5 k = true := by
  intro k hk
  have : (k < 3) := by omega
  rcases this with h
  · exact node_of_chunk chk_5_0 (by omega) (by omega)

theorem chk_nodes : ∀ i < 6, ∀ k < cntF i, chkNode i k = true := by
  intro i hi k hk
  interval_cases i
  · exact level_0 k (by have : cntF 0 = 306936 := rfl; omega)
  · exact level_1 k (by have : cntF 1 = 275264 := rfl; omega)
  · exact level_2 k (by have : cntF 2 = 218400 := rfl; omega)
  · exact level_3 k (by have : cntF 3 = 93312 := rfl; omega)
  · exact level_4 k (by have : cntF 4 = 243 := rfl; omega)
  · exact level_5 k (by have : cntF 5 = 3 := rfl; omega)

/-- the involution `D₀` by its defining property (semantic placeholder; the computable `T0r` replaces
it in `fi24T`, see `TabReal`) -/
@[expose] noncomputable def D0ref (r : ℕ) : ℕ := CFSG.LeanEval.Ore.CertKitBig.app piP (tNat (CFSG.LeanEval.Ore.CertKitBig.app piP⁻¹ r))

/-- **The Fi24' tables**, fully checked, with the semantic `D0` (used to prove `T0r` correct). -/
@[expose] noncomputable def fi24T0 : Fi24Tables :=
  fi24Tab chkLetters D0ref (fun _ _ => rfl)

theorem fi24T0_PT : ∀ i < 6, ∀ k < cntF i, fi24T0.PT i k = PTf i k :=
  tab_PT chkLetters chk_nodes D0ref (fun _ _ => rfl)

/-- the checked tables -/
theorem fi24_checks0 : fi24T0.Checks := checks_of_chk chkLetters chk_nodes D0ref (fun _ _ => rfl)


end CFSG.LeanEval.Ore.Fi24S
