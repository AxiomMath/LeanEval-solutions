module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Defs

set_option maxSynthPendingDepth 3

/-!
# Elementary facts about the generic minimum `genmin` (book 6.4.9)
-/

@[expose] public noncomputable section

open Classical

namespace KLOS.Lift6410

variable {ι : Type*}

/-- `genmin` does not see finite modifications. -/
theorem genmin_congr {g g' : ι → ℝ} (h : {i | g i ≠ g' i}.Finite) : genmin g = genmin g' := by
  unfold genmin
  congr 1
  ext c
  simp only [Set.mem_setOf_eq]
  have key : ∀ {a b : ι → ℝ}, {i | a i ≠ b i}.Finite →
      {i | (a i : EReal) < c}.Finite → {i | (b i : EReal) < c}.Finite := by
    intro a b hab ha
    refine (ha.union hab).subset ?_
    intro i hi
    by_cases h : a i = b i
    · left; simpa [h] using hi
    · right; exact h
  exact ⟨key h, key (by simpa [ne_comm] using h)⟩

/-- A function that is `≥ 1` and has an infinite sublevel set has a finite generic minimum `r ≥ 1`;
and scaling by `K > 0` scales it (modulo finitely many exceptions). -/
theorem genmin_scale {e g : ι → ℝ} (h1 : ∀ i, 1 ≤ e i) (hE : ∃ E : ℝ, {i | e i ≤ E}.Infinite)
    (K : ℝ) (hK : 0 < K) (hg : {i | g i ≠ K * e i}.Finite) :
    ∃ r : ℝ, 1 ≤ r ∧ genmin e = r ∧ (genmin g).toReal = K * r := by
  obtain ⟨E, hE⟩ := hE
  set S : Set EReal := {c | {i | (e i : EReal) < c}.Finite} with hS
  set m := sSup S with hm
  -- below `m` the sublevel sets are finite, above `m` infinite
  have hbelow : ∀ c : EReal, c < m → {i | (e i : EReal) < c}.Finite := by
    intro c hc
    obtain ⟨c', hc'S, hcc'⟩ := lt_sSup_iff.1 hc
    exact hc'S.subset fun i hi => lt_trans hi hcc'
  have habove : ∀ c : EReal, m < c → ¬ {i | (e i : EReal) < c}.Finite := by
    intro c hc hfin
    exact absurd (le_sSup (show c ∈ S from hfin)) (not_le.2 hc)
  have hm1 : (1 : EReal) ≤ m := by
    refine le_of_forall_lt fun c hc => ?_
    obtain ⟨c0, hc0, hc0'⟩ := EReal.lt_iff_exists_real_btwn.1 hc
    refine lt_of_lt_of_le hc0 (le_sSup ?_)
    have : {i | (e i : EReal) < (c0 : EReal)} = ∅ := by
      ext i
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      have : (c0 : EReal) ≤ 1 := hc0'.le
      exact this.trans (by exact_mod_cast h1 i)
    show {i | (e i : EReal) < (c0 : EReal)}.Finite
    rw [this]; exact Set.finite_empty
  have hmE : m ≤ (E : EReal) := by
    refine sSup_le fun c hc => ?_
    by_contra hlt
    rw [not_le] at hlt
    exact hE (hc.subset fun i hi => lt_of_le_of_lt (by exact_mod_cast hi) hlt)
  have hmtop : m ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top E) hmE
  have hmbot : m ≠ ⊥ := ne_bot_of_le_ne_bot (by exact_mod_cast EReal.coe_ne_bot 1) hm1
  set r := m.toReal with hr
  have hmr : m = (r : EReal) := (EReal.coe_toReal hmtop hmbot).symm
  have hr1 : 1 ≤ r := by
    have : ((1 : ℝ) : EReal) ≤ (r : EReal) := by rw [← hmr]; simpa using hm1
    exact_mod_cast this
  refine ⟨r, hr1, hmr, ?_⟩
  -- the scaled function
  have hgenmin : genmin g = ((K * r : ℝ) : EReal) := by
    rw [genmin_congr hg]
    unfold genmin
    set S' : Set EReal := {c | {i | ((K * e i : ℝ) : EReal) < c}.Finite} with hS'
    apply le_antisymm
    · refine sSup_le fun c hc => ?_
      by_contra hlt
      rw [not_le] at hlt
      obtain ⟨c0, hc0, hc0'⟩ := EReal.lt_iff_exists_real_btwn.1 hlt
      have hfin : {i | (e i : EReal) < ((c0 / K : ℝ) : EReal)}.Finite := by
        refine (show {i | ((K * e i : ℝ) : EReal) < c}.Finite from hc).subset fun i hi => ?_
        simp only [Set.mem_setOf_eq] at hi ⊢
        have : K * e i < c0 := by
          have : (e i : ℝ) < c0 / K := by exact_mod_cast hi
          rwa [lt_div_iff₀ hK, mul_comm] at this
        exact lt_trans (by exact_mod_cast this) hc0'
      refine habove ((c0 / K : ℝ) : EReal) ?_ hfin
      rw [hmr]
      have : r < c0 / K := by
        rw [lt_div_iff₀ hK, mul_comm]; exact_mod_cast hc0
      exact_mod_cast this
    · refine le_of_forall_lt fun c hc => ?_
      obtain ⟨c0, hc0, hc0'⟩ := EReal.lt_iff_exists_real_btwn.1 hc
      refine lt_of_lt_of_le hc0 (le_sSup ?_)
      show {i | ((K * e i : ℝ) : EReal) < (c0 : EReal)}.Finite
      refine (hbelow ((c0 / K : ℝ) : EReal) ?_).subset fun i hi => ?_
      · rw [hmr]
        have : c0 / K < r := by
          rw [div_lt_iff₀ hK, mul_comm]; exact_mod_cast hc0'
        exact_mod_cast this
      · simp only [Set.mem_setOf_eq] at hi ⊢
        have : K * e i < c0 := by exact_mod_cast hi
        have : (e i : ℝ) < c0 / K := by rwa [lt_div_iff₀ hK, mul_comm]
        exact_mod_cast this
  rw [hgenmin]; exact EReal.toReal_coe _

end KLOS.Lift6410

end
