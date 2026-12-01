module

public import LeanEval.DirichletWeyl.WeylBoundDraft.LogSpacing
public import LeanEval.DirichletWeyl.WeylBoundDraft.CharacterLargeSieve

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound.ProgressionLogSpacing

open CharacterLargeSieve

variable {q : ℕ} [NeZero q]

omit [NeZero q] in
/-- Equal residue classes have exactly the modulus times their quotient gap. -/
theorem bucket_gap_eq {s : Finset ℕ} {u : (ZMod q)ˣ} {m n : ℕ}
    (hm : m ∈ unitBucket s u) (hn : n ∈ unitBucket s u) :
    (m : ℝ) - n = (q : ℝ) * (((m / q : ℕ) : ℝ) - ((n / q : ℕ) : ℝ)) := by
  classical
  have he : (m : ZMod q) = (n : ZMod q) :=
    (Finset.mem_filter.mp hm).2.trans (Finset.mem_filter.mp hn).2.symm
  have hmod := (ZMod.natCast_eq_natCast_iff' m n q).mp he
  have hm' : ((m % q : ℕ) : ℝ) + (q : ℝ) * (m / q : ℕ) = m := by
    exact_mod_cast Nat.mod_add_div m q
  have hn' : ((n % q : ℕ) : ℝ) + (q : ℝ) * (n / q : ℕ) = n := by
    exact_mod_cast Nat.mod_add_div n q
  rw [hmod] at hm'
  linarith

omit [NeZero q] in
/-- Shifting the quotient gives a positive-integer coordinate on each bucket. -/
theorem bucket_quotient_inj (s : Finset ℕ) (u : (ZMod q)ˣ) :
    Set.InjOn (fun n : ℕ => n / q + 1) (unitBucket s u : Set ℕ) := by
  classical
  intro m hm n hn he
  dsimp only at he
  have hquot : m / q = n / q := by omega
  have hg := bucket_gap_eq hm hn
  rw [hquot, sub_self, mul_zero] at hg
  exact_mod_cast sub_eq_zero.mp hg

omit [NeZero q] in
theorem quotient_mem_Icc {N n : ℕ} (hn : n ∈ Finset.Icc 1 N) :
    n / q + 1 ∈ Finset.Icc 1 (N + 1) := by
  have hnN := (Finset.mem_Icc.mp hn).2
  have hdiv := Nat.div_le_self n q
  exact Finset.mem_Icc.mpr ⟨Nat.succ_le_succ (Nat.zero_le _), Nat.add_le_add_right (hdiv.trans hnN) 1⟩

/-- A reciprocal logarithmic row inside one residue class gains a factor of the modulus. -/
theorem reciprocal_log_bucket_row_le (N : ℕ) (u : (ZMod q)ˣ) (m : ℕ)
    (hm : m ∈ unitBucket (Finset.Icc 1 N) u) :
    (∑ n ∈ unitBucket (Finset.Icc 1 N) u,
      (1 : ℝ) / |Real.log (m : ℝ) - Real.log (n : ℝ)|) ≤
      (2 * (N : ℝ) / q) * (1 + Real.log (N + 1 : ℝ)) := by
  classical
  have hq : 0 < (q : ℝ) := by exact_mod_cast NeZero.pos q
  have hmN := Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1
  have hrow : (∑ n ∈ unitBucket (Finset.Icc 1 N) u,
      (1 : ℝ) / |Real.log (m : ℝ) - Real.log (n : ℝ)|) ≤
      ∑ k ∈ Finset.Icc 1 (N + 1),
        ((N : ℝ) / q) * (1 / |((m / q + 1 : ℕ) : ℝ) - k|) := by
    apply Finset.sum_le_sum_of_injOn (fun n => n / q + 1)
    · exact bucket_quotient_inj _ _
    · intro k hk
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hk
      exact quotient_mem_Icc (Finset.mem_filter.mp hn).1
    · intro n hn
      have hnN := Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1
      calc
        _ ≤ (N : ℝ) / |(m : ℝ) - n| :=
          LogSpacing.reciprocal_log_gap_le (by exact_mod_cast hmN.1)
            (by exact_mod_cast hnN.1) (by exact_mod_cast hmN.2) (by exact_mod_cast hnN.2)
        _ = _ := by
          rw [bucket_gap_eq hm hn, abs_mul, abs_of_pos hq]
          have hshift : ((m / q + 1 : ℕ) : ℝ) - ((n / q + 1 : ℕ) : ℝ) =
              ((m / q : ℕ) : ℝ) - ((n / q : ℕ) : ℝ) := by push_cast; ring
          rw [hshift]
          simp only [div_eq_mul_inv, mul_inv_rev]
          ring
    · intro k hk _
      positivity
  have hd := LogSpacing.reciprocal_distance_row_le (N + 1) (m / q + 1)
    (quotient_mem_Icc (Finset.mem_filter.mp hm).1)
  calc
    _ ≤ _ := hrow
    _ = ((N : ℝ) / q) * (∑ k ∈ Finset.Icc 1 (N + 1),
        (1 : ℝ) / |((m / q + 1 : ℕ) : ℝ) - k|) := by rw [Finset.mul_sum]
    _ ≤ ((N : ℝ) / q) * (2 * (1 + Real.log ((N + 1 : ℕ) : ℝ))) :=
      mul_le_mul_of_nonneg_left hd (by positivity)
    _ = _ := by push_cast; ring

end DirichletWeylBound.ProgressionLogSpacing
