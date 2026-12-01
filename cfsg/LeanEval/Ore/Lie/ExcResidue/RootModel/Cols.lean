module

public import LeanEval.Ore.Lie.ExcResidue.RootModel.Ops

/-!
# Faithfulness of the columns of `xOp`, `yOp`, `infE` (certified executable model, WP3)
-/

public section

namespace CFSG.LeanEval.Ore.ExcResidue.RM

open CFSG.Blueprint CFSG.Blueprint.Chevalley

variable (τ : Tag) {p : ℕ}

/-- Column of `xOp τ (ZMod p) i c` at label number `n`. -/
@[expose] def xCol (i : Fin τ.rank) (c : ZMod p) (n : ℕ) : SV p :=
  match kind τ n with
  | .inl j => (j, 1) :: smulSV (((τ.cartan (τ.idx j) i).natAbs : ZMod p) * c)
      (rv τ (Pi.single i 1))
  | .inr β =>
    if β = Pi.single i 1 then [(n, 1)]
    else if β = -Pi.single i 1 then
      (n, 1) :: (i, c) :: smulSV (c ^ 2) (rv τ (Pi.single i 1))
    else sumR (fun k => smulSV (((sDn τ i β + k).choose k : ZMod p) * c ^ k)
      (rv τ (β + (k : ℤ) • Pi.single i 1))) (sUp τ i β + 1)

/-- Column of `yOp τ (ZMod p) i c` at label number `n`. -/
@[expose] def yCol (i : Fin τ.rank) (c : ZMod p) (n : ℕ) : SV p :=
  match kind τ n with
  | .inl j => (j, 1) :: smulSV (((τ.cartan (τ.idx j) i).natAbs : ZMod p) * c)
      (rv τ (-Pi.single i 1))
  | .inr β =>
    if β = -Pi.single i 1 then [(n, 1)]
    else if β = Pi.single i 1 then
      (n, 1) :: (i, c) :: smulSV (c ^ 2) (rv τ (-Pi.single i 1))
    else sumR (fun k => smulSV (((sUp τ i β + k).choose k : ZMod p) * c ^ k)
      (rv τ (β - (k : ℤ) • Pi.single i 1))) (sDn τ i β + 1)

/-- Column of `infE τ (ZMod p) i` at label number `n`. -/
@[expose] def eCol (i : Fin τ.rank) (n : ℕ) : SV p :=
  match kind τ n with
  | .inl j => smulSV ((τ.cartan (τ.idx j) i).natAbs : ZMod p) (rv τ (Pi.single i 1))
  | .inr β =>
    if β = Pi.single i 1 then []
    else if β = -Pi.single i 1 then [(i, 1)]
    else smulSV ((sDn τ i β + 1 : ℕ) : ZMod p) (rv τ (β + Pi.single i 1))

theorem toVec_single (n : ℕ) (s : ZMod p) :
    toVec τ [(n, s)] = s • Finsupp.single (labelAt τ n) (1 : ZMod p) := by
  simp [toVec_cons, toVec_nil]

theorem xCol_spec (i : Fin τ.rank) (c : ZMod p) (n : ℕ) :
    toVec τ (xCol τ i c n) = xOp τ (ZMod p) i c (Finsupp.single (labelAt τ n) 1) := by
  classical
  unfold xCol
  rcases hk : kind τ n with j | β
  · obtain ⟨hj, hl⟩ := kind_inl τ hk
    rw [hl]
    simp only [xOp, Finsupp.linearCombination_single, one_smul]
    rw [toVec_cons, toVec_smulSV, eval_rv, hVec_eq τ j hj]
    simp [hVec]
  · obtain ⟨hr, hl⟩ := kind_inr τ hk
    rw [hl]
    simp only [xOp, Finsupp.linearCombination_single, one_smul]
    by_cases h1 : β = Pi.single i 1
    · simp [h1, toVec_single, hl]
    · by_cases h2 : β = -Pi.single i 1
      · have hne : (-Pi.single i 1 : Fin τ.rank → ℤ) ≠ Pi.single i 1 :=
          (single_ne_neg_single (τ := τ) i).symm
        subst h2
        simp only [hne, if_false, if_true]
        rw [toVec_cons, toVec_cons, toVec_smulSV, eval_rv]
        simp [hl, hVec_eq τ i i.2, hVec, idx_val]
        abel
      · simp only [h1, h2, if_false]
        rw [toVec_sumR, stringUp_eq_sUp τ hr h1 h2, stringDown_eq_sDn τ hr h1 h2]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [toVec_smulSV, eval_rv]

theorem yCol_spec (i : Fin τ.rank) (c : ZMod p) (n : ℕ) :
    toVec τ (yCol τ i c n) = yOp τ (ZMod p) i c (Finsupp.single (labelAt τ n) 1) := by
  classical
  unfold yCol
  rcases hk : kind τ n with j | β
  · obtain ⟨hj, hl⟩ := kind_inl τ hk
    rw [hl]
    simp only [yOp, Finsupp.linearCombination_single, one_smul]
    rw [toVec_cons, toVec_smulSV, eval_rv, hVec_eq τ j hj]
    simp [hVec]
  · obtain ⟨hr, hl⟩ := kind_inr τ hk
    rw [hl]
    simp only [yOp, Finsupp.linearCombination_single, one_smul]
    by_cases h1 : β = -Pi.single i 1
    · simp [h1, toVec_single, hl]
    · by_cases h2 : β = Pi.single i 1
      · have hne : (Pi.single i 1 : Fin τ.rank → ℤ) ≠ -Pi.single i 1 :=
          single_ne_neg_single (τ := τ) i
        subst h2
        simp only [hne, if_false, if_true]
        rw [toVec_cons, toVec_cons, toVec_smulSV, eval_rv]
        simp [hl, hVec_eq τ i i.2, hVec, idx_val]
        abel
      · simp only [h1, h2, if_false]
        rw [toVec_sumR, stringUp_eq_sUp τ hr h2 h1, stringDown_eq_sDn τ hr h2 h1]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [toVec_smulSV, eval_rv]

theorem eCol_spec (i : Fin τ.rank) (n : ℕ) :
    toVec τ (eCol τ i n) = infE τ (ZMod p) i (Finsupp.single (labelAt τ n) 1) := by
  classical
  unfold eCol
  rcases hk : kind τ n with j | β
  · obtain ⟨hj, hl⟩ := kind_inl τ hk
    rw [hl]
    simp only [infE, Finsupp.linearCombination_single, one_smul]
    rw [toVec_smulSV, eval_rv]
  · obtain ⟨hr, hl⟩ := kind_inr τ hk
    rw [hl]
    simp only [infE, Finsupp.linearCombination_single, one_smul]
    by_cases h1 : β = Pi.single i 1
    · simp [h1, toVec_nil]
    · by_cases h2 : β = -Pi.single i 1
      · subst h2
        have hne : (-Pi.single i 1 : Fin τ.rank → ℤ) ≠ Pi.single i 1 :=
          (single_ne_neg_single (τ := τ) i).symm
        simp only [hne, if_false, if_true]
        rw [toVec_single]
        simp [hVec_eq τ i i.2, hVec, idx_val]
      · simp only [h1, h2, if_false]
        rw [toVec_smulSV, eval_rv, stringDown_eq_sDn τ hr h1 h2]

end CFSG.LeanEval.Ore.ExcResidue.RM
