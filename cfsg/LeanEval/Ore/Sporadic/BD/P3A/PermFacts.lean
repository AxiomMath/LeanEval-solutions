module

public import LeanEval.Ore.Sporadic.BD.P3A.PermChk1
public import LeanEval.Ore.Sporadic.BD.P3A.PermChk2
public import LeanEval.Ore.Sporadic.BD.P3A.PermChk3
public import LeanEval.Ore.Sporadic.Fi22b.Orbits

/-!
# P3A: the permutation-side hypotheses of `hB_of_data`

`aP = c = psiL(c)`, `dP = psiL(d)`, `bP` the word `Bw` in `(aP, dP)`; they lie in `fi22R`, `(aP, bP)` satisfy the corpus
Fi22 relators, the four conjugation identities hold, and the 19 witness words give `witP`.
-/

public section

namespace CFSG.LeanEval.Ore.P3A

open CFSG.LeanEval.Ore.Fi22S CFSG.Sporadic.Bridge CFSG.Sporadic.Bridge.TwoGen CFSG.Monster.B.Fischer

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

set_option maxRecDepth 100000

theorem wordProd_append {G : Type*} [Group G] (x : Nat → G) (w₁ w₂ : List (Nat × Bool)) :
    wordProd x (w₁ ++ w₂) = wordProd x w₁ * wordProd x w₂ := by
  simp [wordProd, List.map_append, List.prod_append]

theorem wordProd_invL {G : Type*} [Group G] (x : Nat → G) (w : List (Nat × Bool)) :
    wordProd x (invL w) = (wordProd x w)⁻¹ := by
  induction w with
  | nil => simp [invL, wordProd]
  | cons l w ih =>
    have h : invL (l :: w) = invL w ++ [(l.1, !l.2)] := by simp [invL]
    rw [h, wordProd_append, ih]
    have e : wordProd x (l :: w) = wordProd x [l] * wordProd x w := by
      rw [← wordProd_append]; rfl
    rw [e, mul_inv_rev]
    congr 1
    obtain ⟨i, s⟩ := l
    cases s <;> simp [wordProd]

@[expose] noncomputable def aP : P := repXP Cw
@[expose] noncomputable def dP : P := repXP Dw
@[expose] noncomputable def bP : P := wordProd (img2 aP dP) Bw

theorem Cw_le : ∀ k ∈ Cw, k ≤ 4 := by decide +kernel
theorem Dw_le : ∀ k ∈ Dw, k ≤ 4 := by decide +kernel

theorem aP_mem : aP ∈ fi22R := repXP_mem_R _
theorem dP_mem : dP ∈ fi22R := repXP_mem_R _
theorem bP_mem : bP ∈ fi22R :=
  wordProd_mem (K := fi22R) (x := img2 aP dP) (fun i => by
    unfold img2; split
    · exact aP_mem
    · exact dP_mem) Bw

theorem pr_a : PR cc aP := code_c ▸ repXC_pr Cw
theorem pr_d : PR dd dP := code_d ▸ repXC_pr Dw
theorem pr_ai : PR ci aP⁻¹ := by
  have := repXC_pr (invX Cw)
  rw [code_ci, repXP_invX _ Cw_le] at this
  exact this
theorem pr_di : PR di dP⁻¹ := by
  have := repXC_pr (invX Dw)
  rw [code_di, repXP_invX _ Dw_le] at this
  exact this

theorem pr_b : PR cb bP := chk_cb ▸ evalG_pr pr_a pr_ai pr_d pr_di Bw
theorem pr_bi : PR bi bP⁻¹ := by
  have := evalG_pr pr_a pr_ai pr_d pr_di (invL Bw)
  rw [chk_bi, wordProd_invL] at this
  exact this

theorem rels_perm : ∀ r ∈ (TauCeti.Sporadic.fi22Presentation).relatorLetters,
    wordProd (img2 aP bP) r = 1 := by
  intro r hr
  rw [CFSG.KD.OrdFi22.rels_eq] at hr
  have h := (List.all_eq_true.1 chk_rels) r hr
  simp only [beq_iff_eq] at h
  have h2 := evalG_pr pr_a pr_ai pr_b pr_bi r
  rw [h] at h2
  exact PR_unique h2 idC_pr

theorem dg_cc_ne : dg cc 0 ≠ 0 := by decide +kernel

theorem aP_ne_one : aP ≠ 1 := by
  intro h
  have h0 := dg_pr pr_a (k := 0) (by norm_num)
  rw [h] at h0
  apply dg_cc_ne
  rw [h0]
  simp [app]

theorem conj_Ca : aP * aP * aP⁻¹ = wordProd (img2 aP bP) [(0, true)] := by
  have h1 := mc_pr (mc_pr pr_a pr_a) pr_ai
  rw [chk_Ca] at h1
  exact PR_unique h1 (evalG_pr pr_a pr_ai pr_b pr_bi _)

theorem conj_Cb : aP * bP * aP⁻¹ = wordProd (img2 aP bP) [(0, true), (1, true), (0, true)] := by
  have h1 := mc_pr (mc_pr pr_a pr_b) pr_ai
  rw [chk_Cb] at h1
  exact PR_unique h1 (evalG_pr pr_a pr_ai pr_b pr_bi _)

theorem conj_Da : dP * aP * dP⁻¹ = wordProd (img2 aP bP) u3w := by
  have h1 := mc_pr (mc_pr pr_d pr_a) pr_di
  rw [chk_Da] at h1
  exact PR_unique h1 (evalG_pr pr_a pr_ai pr_b pr_bi _)

theorem conj_Db : dP * bP * dP⁻¹ = wordProd (img2 aP bP) u4w := by
  have h1 := mc_pr (mc_pr pr_d pr_b) pr_di
  rw [chk_Db] at h1
  exact PR_unique h1 (evalG_pr pr_a pr_ai pr_b pr_bi _)

theorem wit_perm (i : Fin 19) : wordProd (img2 aP dP) (treeWs.getD i []) = witP i := by
  have h := (List.all_eq_true.1 chk_wit) i (List.mem_range.2 i.2)
  simp only [beq_iff_eq] at h
  have h2 := evalG_pr pr_a pr_ai pr_d pr_di (treeWs.getD i [])
  rw [h] at h2
  exact PR_unique h2 (witP_pr i i.2)

theorem letters_lt : (∀ l ∈ u3w, l.1 < 2) ∧ (∀ l ∈ u4w, l.1 < 2) ∧
    (∀ i : Fin 19, ∀ l ∈ treeWs.getD i [], l.1 < 2) := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  have : ∀ i < 19, ∀ l ∈ treeWs.getD i [], l.1 < 2 := by decide +kernel
  exact fun i => this i i.2

end CFSG.LeanEval.Ore.P3A
