module

public import LeanEval.Ore.Sporadic.HNK.Facts

public section

namespace CFSG.LeanEval.Ore.HNK

theorem allR {p : ℕ → Bool} {lo len : ℕ} (h : (List.range' lo len).all p = true) :
    ∀ x, lo ≤ x → x < lo + len → p x = true := by
  intro x h1 h2
  rw [List.all_eq_true] at h
  exact h x (List.mem_range'.2 ⟨x - lo, by omega, by omega⟩)

theorem rangeApp {P : ℕ → Prop} {a b c : ℕ} (h1 : ∀ i, a ≤ i → i < b → P i)
    (h2 : ∀ i, b ≤ i → i < c → P i) : ∀ i, a ≤ i → i < c → P i := by
  intro i ha hc
  by_cases h : i < b
  · exact h1 i ha h
  · exact h2 i (by omega) hc

theorem chkArch_spec {lo len : ℕ} (h : chkArch lo len = true) : ∀ x, lo ≤ x → x < lo + len →
    LJ 0 x = (Ore.HNFix.gN >>> (8 * (12 + 8 * x))) % 4294967296 ∧ LJ 1 x = LJ 0 x ∧
      LJ 2 x = (Ore.HNFix.gN >>> (8 * (12 + 8 * x + 4))) % 4294967296 := by
  intro x h1 h2
  have := allR h x h1 h2
  simpa only [Bool.and_eq_true, beq_iff_eq] using (by simpa [and_assoc] using this)

theorem chkInv_spec {lo len : ℕ} (h : chkInv lo len = true) : ∀ x, lo ≤ x → x < lo + len →
    LJ 1 (LJ 0 x) = x ∧ LJ 3 (LJ 2 x) = x ∧ LJ 5 (LJ 4 x) = x ∧
    LJ 7 (LJ 6 x) = x ∧ LJ 9 (LJ 8 x) = x ∧ LJ 11 (LJ 10 x) = x ∧ LJ 0 (LJ 1 x) = x ∧
    LJ 2 (LJ 3 x) = x ∧ LJ 4 (LJ 5 x) = x ∧ LJ 6 (LJ 7 x) = x ∧ LJ 8 (LJ 9 x) = x ∧
    LJ 10 (LJ 11 x) = x := by
  intro x h1 h2
  have := allR h x h1 h2
  simpa only [Bool.and_eq_true, beq_iff_eq, and_assoc] using this

theorem chkWord_spec {l lo len : ℕ} (h : chkWord l lo len = true) : ∀ x, lo ≤ x → x < lo + len →
    LJ l x = wA (wordOf l) x := by
  intro x h1 h2
  have := allR h x h1 h2
  simpa using this

theorem chkT0_spec {lo len : ℕ} (h : chkT0 lo len = true) : ∀ k, lo ≤ k → k < lo + len →
    k = 0 ∨ (LJ (LAB0 k) (PAR0 k) = k ∧ (LAB0 k = 0 ∨ LAB0 k = 2 ∨ LAB0 k = 3) ∧
      PAR0 k < 1140000 ∧ iterP PAR0 64 k = 0) := by
  intro k h1 h2
  have := allR h k h1 h2
  simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq] at this
  rcases this with h | ⟨⟨⟨ha, hb⟩, hc⟩, hd⟩
  · exact Or.inl h
  · exact Or.inr ⟨ha, (by omega), hc, hd⟩

theorem chkT1_spec {lo len : ℕ} (h : chkT1 lo len = true) : ∀ j, lo ≤ j → j < lo + len →
    PTS1 j < 1140000 ∧ POS1 (PTS1 j) = j ∧ (j = 0 → PTS1 0 = 1) ∧
      (j ≠ 0 → PAR1 j < j ∧ 4 ≤ LAB1 j ∧ LAB1 j < 8 ∧ LJ (LAB1 j) (PTS1 (PAR1 j)) = PTS1 j) := by
  intro j h1 h2
  have := allR h j h1 h2
  by_cases hj : j = 0
  · subst hj
    simp only [beq_self_eq_true, if_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at this
    exact ⟨this.1.1, this.1.2, fun _ => this.2, fun hne => absurd rfl hne⟩
  · have hb : (j == 0) = false := by simpa using hj
    simp only [hb, Bool.false_eq_true, if_false, Bool.and_eq_true, decide_eq_true_eq,
      beq_iff_eq] at this
    obtain ⟨⟨h3, h4⟩, ⟨⟨⟨h5, h6⟩, h7⟩, h8⟩⟩ := this
    exact ⟨h3, h4, fun h => absurd h hj, fun _ => ⟨h5, h6, h7, h8⟩⟩

theorem chkT2_spec {lo len : ℕ} (h : chkT2 lo len = true) : ∀ j, lo ≤ j → j < lo + len →
    PTS2 j < 1140000 ∧ POS2 (PTS2 j) = j ∧ (j = 0 → PTS2 0 = 3) ∧
      (j ≠ 0 → PAR2 j < j ∧ 8 ≤ LAB2 j ∧ LAB2 j < 12 ∧ LJ (LAB2 j) (PTS2 (PAR2 j)) = PTS2 j) := by
  intro j h1 h2
  have := allR h j h1 h2
  by_cases hj : j = 0
  · subst hj
    simp only [beq_self_eq_true, if_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at this
    exact ⟨this.1.1, this.1.2, fun _ => this.2, fun hne => absurd rfl hne⟩
  · have hb : (j == 0) = false := by simpa using hj
    simp only [hb, Bool.false_eq_true, if_false, Bool.and_eq_true, decide_eq_true_eq,
      beq_iff_eq] at this
    obtain ⟨⟨h3, h4⟩, ⟨⟨⟨h5, h6⟩, h7⟩, h8⟩⟩ := this
    exact ⟨h3, h4, fun h => absurd h hj, fun _ => ⟨h5, h6, h7, h8⟩⟩

theorem chkD1_spec {lo len : ℕ} (h : chkD1 lo len = true) : ∀ j, lo ≤ j → j < lo + len →
    iterP PAR1 100 j = 0 := by
  intro j h1 h2
  simpa using allR h j h1 h2

theorem chkD2_spec {lo len : ℕ} (h : chkD2 lo len = true) : ∀ j, lo ≤ j → j < lo + len →
    iterP PAR2 100 j = 0 := by
  intro j h1 h2
  simpa using allR h j h1 h2

theorem chkBnd_spec {lo len : ℕ} (h : chkBnd lo len = true) : ∀ x, lo ≤ x → x < lo + len →
    ∀ l < 12, LJ l x < 1140000 := by
  intro x h1 h2 l hl
  have := allR h x h1 h2
  rw [List.all_eq_true] at this
  simpa using this l (List.mem_range.2 hl)

theorem chkFix_spec (h : chkFix = true) :
    (∀ l, 4 ≤ l → l < 12 → LJ l 0 = 0) ∧ (∀ l, 8 ≤ l → l < 12 → LJ l 1 = 1) := by
  unfold chkFix at h
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq, List.mem_range'] at h
  obtain ⟨h0, h1⟩ := h
  refine ⟨fun l hl1 hl2 => h0 l ⟨l - 4, by omega, by omega⟩, fun l hl1 hl2 =>
    h1 l ⟨l - 8, by omega, by omega⟩⟩

end CFSG.LeanEval.Ore.HNK
