module

public import LeanEval.Ore.Sporadic.Fi22b.XMem
public import LeanEval.Ore.Sporadic.Fi22b.WitConjDefs
public import LeanEval.Ore.Sporadic.Fi22b.WitConjC0
public import LeanEval.Ore.Sporadic.Fi22b.WitConjC1
public import LeanEval.Ore.Sporadic.Fi22b.WitConjC2
public import LeanEval.Ore.Sporadic.Fi22b.WitConjC3
public import LeanEval.Ore.Sporadic.Fi22b.WitConjC4
public import LeanEval.Ore.Sporadic.Fi22b.WitConjC5
public import LeanEval.Ore.Sporadic.Fi22b.WitConjC6
public import LeanEval.Ore.Sporadic.Fi22b.WitConjC7
public import LeanEval.Ore.Sporadic.Fi22b.WitConjC8
public import LeanEval.Ore.Sporadic.Fi22b.WitConjC9
public import LeanEval.Ore.Sporadic.Fi22b.WitConjC10
public import LeanEval.Ore.Sporadic.Fi22b.WitConjC11
public import LeanEval.Ore.Sporadic.Fi22b.WitConjC12
public import LeanEval.Ore.Sporadic.Fi22b.WitConjC13
public import LeanEval.Ore.Sporadic.Fi22b.WitConjC14
public import LeanEval.Ore.Sporadic.Fi22b.WitConjC15
public import LeanEval.Ore.Sporadic.Fi22b.WitConjC16
public import LeanEval.Ore.Sporadic.Fi22b.WitConjC17
public import LeanEval.Ore.Sporadic.Fi22b.WitConjC18

/-!
# Fi22:2: conjugators from the B-side witness permutations to the outer class representatives

`witCQ c` is the packed code of the permutation `psiL(q_c)` (9ea295d6, `Sporadic/B/wit/p3a/q_corpus*.json`,
corpus 3510-point labelling): the image in `fi22R` of the element `q_c` used in the B commutator witness for the
class `witName c`.  `witH c` is a word (letters `0 = fi22U`, `k+1 = lt k`) with
`repXP (witH c) * psiL(q_c) * (repXP (witH c))⁻¹ = repXP (xW.getD (witK c) [])`, checked on packed codes.
-/

public section

namespace CFSG.LeanEval.Ore.Fi22S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

open CFSG.Monster.B.Fischer

theorem xlt_xinv (k : ℕ) (hk : k ≤ 4) : xlt (xinv k) = (xlt k)⁻¹ := by
  unfold xinv xlt
  by_cases h0 : k = 0
  · subst h0; simp [fi22U_inv]
  · have : k - 1 < 4 := by omega
    simp only [h0, if_false]
    have h1 : ((k - 1) ^^^ 1) + 1 ≠ 0 := by omega
    simp only [h1, if_false, Nat.add_sub_cancel]
    have h2 : (k - 1 = 0 ∨ k - 1 = 1 ∨ k - 1 = 2 ∨ k - 1 = 3) := by omega
    rcases h2 with h | h | h | h <;> rw [h] <;> simp [lt, ltOf]

theorem repXP_foldl (W : List ℕ) (a : P) :
    W.foldl (fun acc k => acc * xlt k) a = a * (W.map xlt).prod := by
  induction W generalizing a with
  | nil => simp
  | cons k W ih => simp [List.foldl_cons, ih, mul_assoc]

theorem repXP_invX (W : List ℕ) (hW : ∀ k ∈ W, k ≤ 4) : repXP (invX W) = (repXP W)⁻¹ := by
  unfold repXP invX
  rw [repXP_foldl, repXP_foldl, one_mul, one_mul, List.prod_inv_reverse, List.map_reverse,
    List.map_map]
  congr 1
  rw [List.map_reverse, List.map_map]
  congr 1
  apply List.map_congr_left
  intro k hk
  exact xlt_xinv k (hW k hk)

private theorem PR_unique {x : ℕ} {σ τ : P} (h1 : PR x σ) (h2 : PR x τ) : σ = τ := by
  ext ⟨k, hk⟩
  have a := dg_pr h1 hk
  have b := dg_pr h2 hk
  have : app σ k = app τ k := a.symm.trans b
  simp [app, hk] at this
  exact congrArg Fin.val (Fin.ext this) ▸ rfl

theorem witOK : (List.range 19).all (fun c =>
    mc (mc (repXC (witH.getD c [])) (witCQ.getD c 0)) (repXC (invX (witH.getD c []))) ==
      repXC (xW.getD (witK.getD c 0) [])) = true := by
  rw [List.all_eq_true]
  intro c hc
  have hc' := List.mem_range.1 hc
  interval_cases c
  · simpa only [beq_iff_eq] using (witChk_0).1
  · simpa only [beq_iff_eq] using (witChk_1).1
  · simpa only [beq_iff_eq] using (witChk_2).1
  · simpa only [beq_iff_eq] using (witChk_3).1
  · simpa only [beq_iff_eq] using (witChk_4).1
  · simpa only [beq_iff_eq] using (witChk_5).1
  · simpa only [beq_iff_eq] using (witChk_6).1
  · simpa only [beq_iff_eq] using (witChk_7).1
  · simpa only [beq_iff_eq] using (witChk_8).1
  · simpa only [beq_iff_eq] using (witChk_9).1
  · simpa only [beq_iff_eq] using (witChk_10).1
  · simpa only [beq_iff_eq] using (witChk_11).1
  · simpa only [beq_iff_eq] using (witChk_12).1
  · simpa only [beq_iff_eq] using (witChk_13).1
  · simpa only [beq_iff_eq] using (witChk_14).1
  · simpa only [beq_iff_eq] using (witChk_15).1
  · simpa only [beq_iff_eq] using (witChk_16).1
  · simpa only [beq_iff_eq] using (witChk_17).1
  · simpa only [beq_iff_eq] using (witChk_18).1

theorem witH_letters : ∀ c < 19, ∀ k ∈ witH.getD c [], k ≤ 4 := by
  decide +kernel

/-- the conjugation identity -/
theorem witconj (c : ℕ) (hc : c < 19) (σ : P) (hσ : PR (witCQ.getD c 0) σ) :
    repXP (witH.getD c []) * σ * (repXP (witH.getD c [])) ⁻¹ = repXP (xW.getD (witK.getD c 0) []) := by
  have h1 := (List.all_eq_true.1 witOK) c (List.mem_range.2 hc)
  simp only [beq_iff_eq] at h1
  have h2 : PR (mc (mc (repXC (witH.getD c [])) (witCQ.getD c 0)) (repXC (invX (witH.getD c []))))
      (repXP (witH.getD c []) * σ * repXP (invX (witH.getD c []))) :=
    mc_pr (mc_pr (repXC_pr _) hσ) (repXC_pr _)
  rw [h1] at h2
  rw [repXP_invX _ (witH_letters c hc)] at h2
  exact PR_unique h2 (repXC_pr _)


/-- the perm `psiL(q_c)`, expressed through the representative: `h⁻¹ * rep * h` -/
@[expose] noncomputable def witP (c : ℕ) : P :=
  (repXP (witH.getD c []))⁻¹ * repXP (xW.getD (witK.getD c 0) []) * repXP (witH.getD c [])

theorem witOK2 : (List.range 19).all (fun c =>
    mc (mc (repXC (invX (witH.getD c []))) (repXC (xW.getD (witK.getD c 0) [])))
      (repXC (witH.getD c [])) == witCQ.getD c 0) = true := by
  rw [List.all_eq_true]
  intro c hc
  have hc' := List.mem_range.1 hc
  interval_cases c
  · simpa only [beq_iff_eq] using (witChk_0).2
  · simpa only [beq_iff_eq] using (witChk_1).2
  · simpa only [beq_iff_eq] using (witChk_2).2
  · simpa only [beq_iff_eq] using (witChk_3).2
  · simpa only [beq_iff_eq] using (witChk_4).2
  · simpa only [beq_iff_eq] using (witChk_5).2
  · simpa only [beq_iff_eq] using (witChk_6).2
  · simpa only [beq_iff_eq] using (witChk_7).2
  · simpa only [beq_iff_eq] using (witChk_8).2
  · simpa only [beq_iff_eq] using (witChk_9).2
  · simpa only [beq_iff_eq] using (witChk_10).2
  · simpa only [beq_iff_eq] using (witChk_11).2
  · simpa only [beq_iff_eq] using (witChk_12).2
  · simpa only [beq_iff_eq] using (witChk_13).2
  · simpa only [beq_iff_eq] using (witChk_14).2
  · simpa only [beq_iff_eq] using (witChk_15).2
  · simpa only [beq_iff_eq] using (witChk_16).2
  · simpa only [beq_iff_eq] using (witChk_17).2
  · simpa only [beq_iff_eq] using (witChk_18).2
/-- `witCQ c` is the packed code of `witP c` -/
theorem witP_pr (c : ℕ) (hc : c < 19) : PR (witCQ.getD c 0) (witP c) := by
  have h1 := (List.all_eq_true.1 witOK2) c (List.mem_range.2 hc)
  simp only [beq_iff_eq] at h1
  have h2 := mc_pr (mc_pr (repXC_pr (invX (witH.getD c []))) (repXC_pr (xW.getD (witK.getD c 0) [])))
    (repXC_pr (witH.getD c []))
  rw [h1, repXP_invX _ (witH_letters c hc)] at h2
  exact h2

theorem witP_mem_R (c : ℕ) : witP c ∈ fi22R := by
  unfold witP
  exact fi22R.mul_mem (fi22R.mul_mem (fi22R.inv_mem (repXP_mem_R _)) (repXP_mem_R _)) (repXP_mem_R _)

theorem witP_conj (c : ℕ) :
    repXP (witH.getD c []) * witP c * (repXP (witH.getD c []))⁻¹ =
      repXP (xW.getD (witK.getD c 0) []) := by
  unfold witP; group

end CFSG.LeanEval.Ore.Fi22S
