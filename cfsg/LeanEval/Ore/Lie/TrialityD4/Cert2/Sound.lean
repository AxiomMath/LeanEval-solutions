module

public import LeanEval.Ore.Lie.TrialityD4.Cert2.Chk0_0
public import LeanEval.Ore.Lie.TrialityD4.Cert2.Chk0_1
public import LeanEval.Ore.Lie.TrialityD4.Cert2.Chk0_2
public import LeanEval.Ore.Lie.TrialityD4.Cert2.Chk0_3
public import LeanEval.Ore.Lie.TrialityD4.Cert2.Chk1_0
public import LeanEval.Ore.Lie.TrialityD4.Cert2.Chk1_1
public import LeanEval.Ore.Lie.TrialityD4.Cert2.Chk1_2
public import LeanEval.Ore.Lie.TrialityD4.Cert2.Chk1_3
public import LeanEval.Ore.Lie.TrialityD4.Cert2.Chk2_0
public import LeanEval.Ore.Lie.TrialityD4.Cert2.Chk2_1
public import LeanEval.Ore.Lie.TrialityD4.Cert2.Chk2_2
public import LeanEval.Ore.Lie.TrialityD4.Cert2.Chk2_3
public import LeanEval.Ore.Lie.TrialityD4.Cert2.Chk3_0
public import LeanEval.Ore.Lie.TrialityD4.Cert2.Chk3_1
public import LeanEval.Ore.Lie.TrialityD4.Cert2.Chk3_2
public import LeanEval.Ore.Lie.TrialityD4.Cert2.Chk3_3
public import LeanEval.Ore.Lie.TrialityD4.Cert2.Chk4_0
public import LeanEval.Ore.Lie.TrialityD4.Cert2.Chk4_1
public import LeanEval.Ore.Lie.TrialityD4.Cert2.Chk4_2
public import LeanEval.Ore.Lie.TrialityD4.Cert2.Chk4_3
public import LeanEval.Ore.Lie.TrialityD4.Cert2.Chk5_0
public import LeanEval.Ore.Lie.TrialityD4.Cert2.Chk5_1
public import LeanEval.Ore.Lie.TrialityD4.Cert2.Chk5_2
public import LeanEval.Ore.Lie.TrialityD4.Cert2.Chk5_3
public import LeanEval.Ore.Lie.TrialityD4.Cert2.Chk6_0
public import LeanEval.Ore.Lie.TrialityD4.Cert2.Chk6_1
public import LeanEval.Ore.Lie.TrialityD4.Cert2.Chk6_2
public import LeanEval.Ore.Lie.TrialityD4.Cert2.Chk6_3
public import LeanEval.Ore.Lie.TrialityD4.Cert2.Chk7_0
public import LeanEval.Ore.Lie.TrialityD4.Cert2.Chk7_1
public import LeanEval.Ore.Lie.TrialityD4.Cert2.Chk7_2
public import LeanEval.Ore.Lie.TrialityD4.Cert2.Chk7_3

/-! Soundness of the kernel tables `Chk*_*`: every generator maps every point to the point
its permutation says, coordinatewise. -/

@[expose] public section

namespace CFSG.LeanEval.Ore.TrialityD4Cert2

open CFSG.Quasithin CFSG.LieType.SeitzGeneration.ExcWideThree.D4TwF2Chain

theorem chkGo_sound (k : ℕ) : ∀ (rs js : List ℕ), chkGo k rs js = true →
    ∀ i < rs.length, rowOK k (rs.getD i 0) (rowsP.getD (js.getD i 0) 0) = true
  | r :: rs, j :: js, h, i, hi => by
      simp only [chkGo, Bool.and_eq_true] at h
      cases i with
      | zero => simpa using h.1
      | succ i => simpa using chkGo_sound k rs js h.2 i (by simpa using hi)
  | [], [], _, i, hi => by simp at hi
  | [], _ :: _, h, _, _ => by simp [chkGo] at h
  | _ :: _, [], h, _, _ => by simp [chkGo] at h

theorem getD_chunk (l : List ℕ) (a b i : ℕ) (hi : i < b) :
    ((l.drop a).take b).getD i 0 = l.getD (a + i) 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_take, hi, List.getElem?_drop]

theorem rowsP_length : rowsP.length = 819 := by decide +kernel

theorem of_chunk {k a : ℕ} (h : chkGo k ((rowsP.drop a).take 205) ((permL k |>.drop a).take 205) = true)
    (i : ℕ) (hai : a ≤ i) (hi : i < a + 205) (hi' : i < 819) :
    rowOK k (rowsP.getD i 0) (rowsP.getD ((permL k).getD i 0) 0) = true := by
  have hl : i - a < ((rowsP.drop a).take 205).length := by
    simp only [List.length_take, List.length_drop, rowsP_length]; omega
  have := chkGo_sound k _ _ h (i - a) hl
  rwa [getD_chunk _ _ _ _ (by omega), getD_chunk _ _ _ _ (by omega), Nat.add_sub_cancel' hai]
    at this

theorem of_chunks (k : ℕ)
    (h0 : chkGo k ((rowsP.drop 0).take 205) ((permL k |>.drop 0).take 205) = true)
    (h1 : chkGo k ((rowsP.drop 205).take 205) ((permL k |>.drop 205).take 205) = true)
    (h2 : chkGo k ((rowsP.drop 410).take 205) ((permL k |>.drop 410).take 205) = true)
    (h3 : chkGo k ((rowsP.drop 615).take 205) ((permL k |>.drop 615).take 205) = true) :
    ∀ i < 819, rowOK k (rowsP.getD i 0) (rowsP.getD ((permL k).getD i 0) 0) = true := by
  intro i hi
  rcases (by omega : i < 205 ∨ (205 ≤ i ∧ i < 410) ∨ (410 ≤ i ∧ i < 615) ∨ 615 ≤ i) with
    h | ⟨h, h'⟩ | ⟨h, h'⟩ | h
  · exact of_chunk h0 i (by omega) (by omega) hi
  · exact of_chunk h1 i h (by omega) hi
  · exact of_chunk h2 i h (by omega) hi
  · exact of_chunk h3 i h (by omega) hi

theorem rowOK_all (k : ℕ) (hk : k < 8) : ∀ i < 819,
    rowOK k (rowsP.getD i 0) (rowsP.getD ((permL k).getD i 0) 0) = true := by
  interval_cases k
  · exact of_chunks 0 chk_0_0 chk_0_1 chk_0_2 chk_0_3
  · exact of_chunks 1 chk_1_0 chk_1_1 chk_1_2 chk_1_3
  · exact of_chunks 2 chk_2_0 chk_2_1 chk_2_2 chk_2_3
  · exact of_chunks 3 chk_3_0 chk_3_1 chk_3_2 chk_3_3
  · exact of_chunks 4 chk_4_0 chk_4_1 chk_4_2 chk_4_3
  · exact of_chunks 5 chk_5_0 chk_5_1 chk_5_2 chk_5_3
  · exact of_chunks 6 chk_6_0 chk_6_1 chk_6_2 chk_6_3
  · exact of_chunks 7 chk_7_0 chk_7_1 chk_7_2 chk_7_3

/-- The coordinate form of `rowOK_all`. -/
theorem genR_rows (k : ℕ) (hk : k < 8) (i : ℕ) (hi : i < 819) (q : ℕ) (hq : q < 28) :
    genR frobE 1 (GF8.ofNat' 2) (GF8.ofNat' 4) k
        (fun j => if j < 28 then unp (rowsP.getD i 0) j else 0) q =
      unp (rowsP.getD ((permL k).getD i 0) 0) q := by
  have h := rowOK_all k hk i hi
  simp only [rowOK, List.all_eq_true, List.mem_range, beq_iff_eq] at h
  exact h q hq

/-- The generator lists are involutions of `range 819`. -/
theorem permL_spec : ∀ k < 8, (permL k).length = 819 ∧ ∀ i < 819,
    (permL k).getD i 0 < 819 ∧ (permL k).getD ((permL k).getD i 0) 0 = i := by
  decide +kernel

end CFSG.LeanEval.Ore.TrialityD4Cert2
