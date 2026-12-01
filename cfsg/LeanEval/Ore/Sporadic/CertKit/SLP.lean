module

public import LeanEval.Ore.Sporadic.CertKit.Search

/-!
# Straight-line programs of coded permutations, and the data-to-`Setup` plumbing

An element is a pair `(code of τ, code of τ⁻¹)`; programs build new elements by products and by
swapping the two components.
-/

public section

namespace CFSG.LeanEval.Ore.CertKit

open Equiv CFSG.LeanEval.Ore.Sporadic

variable {n : ℕ}

/-- One straight-line-program step on pairs (element, inverse): multiply two earlier entries, or invert one. -/
@[expose] def slpStep (E : Enc n) (L : List (ℕ × ℕ)) (s : ℕ × ℕ × ℕ) : ℕ × ℕ :=
  let a := L.getD s.2.1 (E.idC, E.idC)
  let b := L.getD s.2.2 (E.idC, E.idC)
  if s.1 = 0 then (E.mc a.1 b.1, E.mc b.2 a.2) else (a.2, a.1)

/-- Evaluate a straight-line program, appending the result of each step to the list. -/
@[expose] def slpEval (E : Enc n) (E0 : List (ℕ × ℕ)) (prog : List (ℕ × ℕ × ℕ)) :
    List (ℕ × ℕ) :=
  prog.foldl (fun L s => L ++ [slpStep E L s]) E0

/-- Every entry of `L` is a pair of codes of an element `τ ∈ Gp` and of `τ⁻¹`. -/
@[expose] def SlpValid (E : Enc n) (Gp : Subgroup (P n)) (L : List (ℕ × ℕ)) : Prop :=
  ∀ e ∈ L, ∃ τ ∈ Gp, E.PR e.1 τ ∧ E.PR e.2 τ⁻¹

/-- Every entry of a valid straight-line list is a pair of codes of `τ, τ⁻¹` with `τ ∈ Gp`. -/
theorem SlpValid.getD {E : Enc n} {Gp : Subgroup (P n)} {L : List (ℕ × ℕ)}
    (h : SlpValid E Gp L) (k : ℕ) :
    ∃ τ ∈ Gp, E.PR (L.getD k (E.idC, E.idC)).1 τ ∧ E.PR (L.getD k (E.idC, E.idC)).2 τ⁻¹ := by
  by_cases hk : k < L.length
  · have : L.getD k (E.idC, E.idC) = L[k] := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
    rw [this]
    exact h _ (List.getElem_mem hk)
  · have : L.getD k (E.idC, E.idC) = (E.idC, E.idC) := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : L.length ≤ k)]
    rw [this]
    refine ⟨1, Gp.one_mem, E.idC_pr, ?_⟩
    rw [inv_one]; exact E.idC_pr

/-- One straight-line step preserves validity. -/
theorem slpStep_valid {E : Enc n} {Gp : Subgroup (P n)} {L : List (ℕ × ℕ)}
    (h : SlpValid E Gp L) (s : ℕ × ℕ × ℕ) :
    ∃ τ ∈ Gp, E.PR (slpStep E L s).1 τ ∧ E.PR (slpStep E L s).2 τ⁻¹ := by
  obtain ⟨τ1, h1, e1, f1⟩ := h.getD s.2.1
  obtain ⟨τ2, h2, e2, f2⟩ := h.getD s.2.2
  unfold slpStep
  by_cases hs : s.1 = 0
  · simp only [hs, if_true]
    refine ⟨τ1 * τ2, Gp.mul_mem h1 h2, E.mc_pr e1 e2, ?_⟩
    rw [mul_inv_rev]
    exact E.mc_pr f2 f1
  · simp only [hs, if_false]
    exact ⟨τ1⁻¹, Gp.inv_mem h1, f1, by rw [inv_inv]; exact e1⟩

/-- Evaluating a straight-line program preserves `SlpValid`. -/
theorem slpEval_valid {E : Enc n} {Gp : Subgroup (P n)} {E0 : List (ℕ × ℕ)}
    (h0 : SlpValid E Gp E0) (prog : List (ℕ × ℕ × ℕ)) : SlpValid E Gp (slpEval E E0 prog) := by
  unfold slpEval
  suffices H : ∀ (prog : List (ℕ × ℕ × ℕ)) (L : List (ℕ × ℕ)), SlpValid E Gp L →
      SlpValid E Gp (prog.foldl (fun L s => L ++ [slpStep E L s]) L) by exact H prog E0 h0
  intro prog
  induction prog with
  | nil => intro L hL; exact hL
  | cons s prog ih =>
    intro L hL
    apply ih
    intro e he
    rcases List.mem_append.1 he with he | he
    · exact hL e he
    · rw [List.mem_singleton] at he
      subst he
      exact slpStep_valid hL s

/-! ### Power pairs -/

/-- `ppl E cg cg2 k a a2` lists the `k` consecutive pairs `(a·cg^i, a2·cg2^i)` of codes of simultaneous powers. -/
@[expose] def ppl (E : Enc n) (cg cg2 : ℕ) : ℕ → ℕ → ℕ → List (ℕ × ℕ)
  | 0, _, _ => []
  | k + 1, a, a2 => (a, a2) :: ppl E cg cg2 k (E.mc cg a) (E.mc cg2 a2)

/-- `ppl` yields pairs of codes of `(g ^ e, g2 ^ e)`. -/
theorem ppl_spec {E : Enc n} {g g2 : P n} {cg cg2 : ℕ} (hg : E.PR cg g) (hg2 : E.PR cg2 g2)
    (k : ℕ) : ∀ (m : ℕ) (a a2 : ℕ), E.PR a (g ^ m) → E.PR a2 (g2 ^ m) →
      ∀ pr ∈ ppl E cg cg2 k a a2, ∃ e : ℕ, E.PR pr.1 (g ^ e) ∧ E.PR pr.2 (g2 ^ e) := by
  induction k with
  | zero => intro m a a2 _ _ pr h; simp [ppl] at h
  | succ k ih =>
    intro m a a2 ha ha2 pr h
    simp only [ppl, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨m, ha, ha2⟩
    · refine ih (m + 1) _ _ ?_ ?_ pr h
      · rw [pow_succ']; exact E.mc_pr hg ha
      · rw [pow_succ']; exact E.mc_pr hg2 ha2

/-! ### Label invariance from generators -/

/-- A label table invariant under two generators is invariant under every element of the subgroup they generate. -/
theorem lab_inv_of_gens {A B : P n} (L : ℕ → ℕ → ℕ)
    (hA : ∀ p q, p < n → q < n → L (app A p) (app A q) = L p q)
    (hB : ∀ p q, p < n → q < n → L (app B p) (app B q) = L p q) :
    ∀ σ ∈ Subgroup.closure ({A, B} : Set (P n)), ∀ p q, p < n → q < n →
      L (app σ p) (app σ q) = L p q := by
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

end CFSG.LeanEval.Ore.CertKit
