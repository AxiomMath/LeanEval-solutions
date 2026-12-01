module

public import LeanEval.Ore.Lie.G2.Three.Search

/-!
# Straight-line programs of coded permutations, and the data-to-`Setup` plumbing

An element is a pair `(code of τ, code of τ⁻¹)`; programs build new elements by products and by
swapping the two components.
-/

public section

namespace CFSG.LeanEval.Ore.G2S

open Equiv CFSG.LeanEval.Ore.Sporadic

@[expose] def slpStep (E : List (ℕ × ℕ)) (s : ℕ × ℕ × ℕ) : ℕ × ℕ :=
  let a := E.getD s.2.1 (idC, idC)
  let b := E.getD s.2.2 (idC, idC)
  if s.1 = 0 then (mc a.1 b.1, mc b.2 a.2) else (a.2, a.1)

@[expose] def slpEval (E0 : List (ℕ × ℕ)) (prog : List (ℕ × ℕ × ℕ)) : List (ℕ × ℕ) :=
  prog.foldl (fun E s => E ++ [slpStep E s]) E0

@[expose] def SlpValid (Gp : Subgroup P702) (E : List (ℕ × ℕ)) : Prop :=
  ∀ e ∈ E, ∃ τ ∈ Gp, cd τ = e.1 ∧ cd τ⁻¹ = e.2

theorem SlpValid.getD {Gp : Subgroup P702} {E : List (ℕ × ℕ)} (h : SlpValid Gp E) (k : ℕ) :
    ∃ τ ∈ Gp, cd τ = (E.getD k (idC, idC)).1 ∧ cd τ⁻¹ = (E.getD k (idC, idC)).2 := by
  by_cases hk : k < E.length
  · have : E.getD k (idC, idC) = E[k] := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
    rw [this]
    exact h _ (List.getElem_mem hk)
  · have : E.getD k (idC, idC) = (idC, idC) := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : E.length ≤ k)]
    rw [this]
    exact ⟨1, Gp.one_mem, by simp [cd_one, idC], by simp [cd_one, idC]⟩

theorem slpStep_valid {Gp : Subgroup P702} {E : List (ℕ × ℕ)} (h : SlpValid Gp E)
    (s : ℕ × ℕ × ℕ) : ∃ τ ∈ Gp, cd τ = (slpStep E s).1 ∧ cd τ⁻¹ = (slpStep E s).2 := by
  obtain ⟨τ1, h1, e1, f1⟩ := h.getD s.2.1
  obtain ⟨τ2, h2, e2, f2⟩ := h.getD s.2.2
  unfold slpStep
  by_cases hs : s.1 = 0
  · simp only [hs, if_true]
    refine ⟨τ1 * τ2, Gp.mul_mem h1 h2, ?_, ?_⟩
    · rw [cd_mul', e1, e2]
    · rw [mul_inv_rev, cd_mul', f1, f2]
  · simp only [hs, if_false]
    exact ⟨τ1⁻¹, Gp.inv_mem h1, f1, by rw [inv_inv]; exact e1⟩

theorem slpEval_valid {Gp : Subgroup P702} {E0 : List (ℕ × ℕ)} (h0 : SlpValid Gp E0)
    (prog : List (ℕ × ℕ × ℕ)) : SlpValid Gp (slpEval E0 prog) := by
  unfold slpEval
  suffices H : ∀ (prog : List (ℕ × ℕ × ℕ)) (E : List (ℕ × ℕ)), SlpValid Gp E →
      SlpValid Gp (prog.foldl (fun E s => E ++ [slpStep E s]) E) by exact H prog E0 h0
  intro prog
  induction prog with
  | nil => intro E hE; exact hE
  | cons s prog ih =>
    intro E hE
    apply ih
    intro e he
    rcases List.mem_append.1 he with he | he
    · exact hE e he
    · rw [List.mem_singleton] at he
      subst he
      exact slpStep_valid hE s

/-! ### Power pairs -/

@[expose] def ppl (cg cg2 : ℕ) : ℕ → ℕ → ℕ → List (ℕ × ℕ)
  | 0, _, _ => []
  | k + 1, a, a2 => (a, a2) :: ppl cg cg2 k (mc cg a) (mc cg2 a2)

theorem ppl_spec {g g2 : P702} (k : ℕ) : ∀ m : ℕ, ∀ pr ∈ ppl (cd g) (cd g2) k (cd (g ^ m)) (cd (g2 ^ m)),
    ∃ e : ℕ, pr = (cd (g ^ e), cd (g2 ^ e)) := by
  induction k with
  | zero => intro m pr h; simp [ppl] at h
  | succ k ih =>
    intro m pr h
    simp only [ppl, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨m, rfl⟩
    · apply ih (m + 1) pr
      have e1 : mc (cd g) (cd (g ^ m)) = cd (g ^ (m + 1)) := by rw [← cd_mul', ← pow_succ']
      have e2 : mc (cd g2) (cd (g2 ^ m)) = cd (g2 ^ (m + 1)) := by rw [← cd_mul', ← pow_succ']
      rw [e1, e2] at h
      exact h

/-! ### Label invariance from generators -/

theorem lab_inv_of_gens {A B : P702} (LT : List ℕ)
    (hA : ∀ p q, p < 702 → q < 702 → labf LT (app A p) (app A q) = labf LT p q)
    (hB : ∀ p q, p < 702 → q < 702 → labf LT (app B p) (app B q) = labf LT p q) :
    ∀ σ ∈ Subgroup.closure ({A, B} : Set P702), ∀ p q, p < 702 → q < 702 →
      labf LT (app σ p) (app σ q) = labf LT p q := by
  intro σ hσ
  induction hσ using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with rfl | hx
    · exact hA
    · rw [Set.mem_singleton_iff] at hx; subst hx; exact hB
  | one => intro p q _ _; simp [app_one]
  | mul x y _ _ hx hy =>
    intro p q hp hq
    rw [app_mul, app_mul, hx _ _ (app_lt y hp) (app_lt y hq), hy _ _ hp hq]
  | inv x _ hx =>
    intro p q hp hq
    have := hx (app x⁻¹ p) (app x⁻¹ q) (app_lt _ hp) (app_lt _ hq)
    rw [app_app_inv, app_app_inv] at this
    exact this.symm

end CFSG.LeanEval.Ore.G2S
