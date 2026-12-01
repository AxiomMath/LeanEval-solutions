module

public import LeanEval.Ore.Sporadic.Fi22b.ClassWordsX

/-!
# Fi22:2: fixed-point counts of powers as conjugacy invariants

`fixCnt c` counts the fixed points of the permutation with packed code `c`; `cntAt W n i` is the
count for `repXP W ^ (i + 1)`, computed from the packed powers `pwl2`.
-/

public section

namespace CFSG.LeanEval.Ore.Fi22S

/-- Number of fixed points of the permutation with packed code `c`. -/
@[expose] noncomputable def fixCnt (c : ℕ) : ℕ :=
  ((List.range 3510).filter fun y => decide (dg c y = y)).length

theorem fixCnt_pr {c : ℕ} {σ : P} (h : PR c σ) :
    fixCnt c = Fintype.card {y : Fin 3510 // σ y = y} := by
  classical
  have e1 : fixCnt c = ((Finset.range 3510).filter fun y => dg c y = y).card := rfl
  rw [e1, Fintype.card_subtype]
  symm
  refine Finset.card_bij (fun y _ => y.val) (fun y hy => ?_) (fun a _ b _ hab => Fin.ext hab)
    (fun y hy => ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    simp only [Finset.mem_filter, Finset.mem_range]
    refine ⟨y.2, ?_⟩
    rw [dg_pr h y.2]
    simp [app, y.2, hy]
  · simp only [Finset.mem_filter, Finset.mem_range] at hy
    refine ⟨⟨y, hy.1⟩, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    apply Fin.ext
    have := hy.2
    rw [dg_pr h hy.1] at this
    simpa [app, hy.1] using this

theorem card_fix_conj {σ τ : P} (h : IsConj σ τ) :
    Fintype.card {y : Fin 3510 // σ y = y} = Fintype.card {y : Fin 3510 // τ y = y} := by
  obtain ⟨c, hc⟩ := isConj_iff.1 h
  refine Fintype.card_congr (Equiv.subtypeEquiv c fun y => ?_)
  have : τ (c y) = c (σ y) := by
    rw [← hc]; simp [Equiv.Perm.mul_apply]
  rw [this]; exact c.injective.eq_iff.symm

/-- Fixed-point count of the `(i+1)`-st power of the representative of `W`. -/
@[expose] noncomputable def cntAt (W : List ℕ) (n i : ℕ) : ℕ :=
  fixCnt ((pwl2 (repXC W) (repXC W) n).getD i (idC, idC)).1

theorem pwl2_getD {g : P} {cg : ℕ} (h : PR cg g) :
    ∀ n i, i < n → PR ((pwl2 cg cg n).getD i (idC, idC)).1 (g ^ (i + 1)) := by
  intro n
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    intro i hi
    have hlen : (pwl2 cg cg n).length = n := by
      clear ih hi
      induction n with
      | zero => rfl
      | succ m ihm => simp [pwl2, ihm]
    by_cases hin : i < n
    · have : (pwl2 cg cg (n + 1)).getD i (idC, idC) = (pwl2 cg cg n).getD i (idC, idC) := by
        simp only [pwl2]
        rw [List.getD_append _ _ _ _ (by omega)]
      rw [this]; exact ih i hin
    · have hi' : i = n := by omega
      subst hi'
      have : (pwl2 cg cg (i + 1)).getD i (idC, idC) =
          (mc cg ((pwl2 cg cg i).getLastD (idC, idC)).1,
            mc cg ((pwl2 cg cg i).getLastD (idC, idC)).2) := by
        simp only [pwl2]
        rw [List.getD_append_right _ _ _ _ (by omega)]
        simp [hlen]
      rw [this]
      have h1 := (pwl2_pr h h i).1.1
      rw [pow_succ']
      exact mc_pr h h1

theorem cntAt_eq {W : List ℕ} {n i : ℕ} (hi : i < n) :
    cntAt W n i = Fintype.card {y : Fin 3510 // (repXP W ^ (i + 1)) y = y} :=
  fixCnt_pr (pwl2_getD (repXC_pr W) n i hi)

/-- Conjugate representatives have equal fixed-point counts of all powers. -/
theorem cntAt_conj {W W' : List ℕ} {n i : ℕ} (hi : i < n) (h : IsConj (repXP W) (repXP W')) :
    cntAt W n i = cntAt W' n i := by
  rw [cntAt_eq hi, cntAt_eq hi]
  exact card_fix_conj (h.pow (i + 1))

end CFSG.LeanEval.Ore.Fi22S
