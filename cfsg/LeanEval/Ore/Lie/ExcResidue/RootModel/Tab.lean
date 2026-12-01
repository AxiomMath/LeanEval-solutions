module

public import LeanEval.Ore.Lie.ExcResidue.RootModel.GenPinned

/-!
# Literal column tables for the letter operators (certified executable model, WP3)

A table is a list of columns `List (ℕ × ℕ)` (index, coefficient as a natural number).
`chkTab` checks a table against the proven columns `xCol`/`yCol`/`eCol` (by `decide +kernel`),
after which `Tabs.ops` is an `FOps` whose operators look columns up in the tables
(falling back to the proven columns outside the table, which the kernel never evaluates).
-/

public section

namespace CFSG.LeanEval.Ore.ExcResidue.RM

open CFSG.Blueprint CFSG.Blueprint.Chevalley

variable {τ : Tag} {p : ℕ}

abbrev Tbl := List (List (ℕ × ℕ))

@[expose] def decCol (c : List (ℕ × ℕ)) : SV p := c.map fun e => (e.1, (e.2 : ZMod p))

@[expose] def tabCol (T : Tbl) (dflt : ℕ → SV p) (n : ℕ) : SV p :=
  match T[n]? with
  | some c => decCol c
  | none => dflt n

/-- The table agrees with `col` (up to normalisation) on its first `N` columns. -/
@[expose] def chkTab (N : ℕ) (T : Tbl) (col : ℕ → SV p) : Bool :=
  decide (T.length = N) && (List.range N).all fun n =>
    decide (addSV (col n) [] = (decCol (T.getD n []) : SV p))

theorem tabCol_spec (T : Tbl) (col : ℕ → SV p) (N : ℕ) (h : chkTab N T col = true)
    (n : ℕ) : toVec τ (tabCol T col n) = toVec τ (col n) := by
  simp only [chkTab, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨hl, h⟩ := h
  unfold tabCol
  cases hT : T[n]? with
  | none => rfl
  | some c =>
    have hn : n < N := by
      have := (List.getElem?_eq_some_iff.1 hT).1; omega
    have := h n hn
    have hg : T.getD n [] = c := by
      rw [List.getD_eq_getElem?_getD, hT]; rfl
    rw [hg] at this
    show toVec τ (decCol c) = _
    rw [← this, toVec_addSV, toVec_nil, add_zero]

/-- Tables for the letter operators of every node: `x(1), x(-1), y(1), y(-1), infE`. -/
structure Tabs where
  x1 : List Tbl
  xm : List Tbl
  y1 : List Tbl
  ym : List Tbl
  e : List Tbl

/-- All tables agree with the proven columns. -/
@[expose] def Tabs.ok (τ : Tag) (p : ℕ) (T : Tabs) (N : ℕ) : Prop :=
  ∀ i : Fin τ.rank,
    chkTab N (T.x1.getD i []) (xCol τ i (1 : ZMod p)) = true ∧
    chkTab N (T.xm.getD i []) (xCol τ i (-1 : ZMod p)) = true ∧
    chkTab N (T.y1.getD i []) (yCol τ i (1 : ZMod p)) = true ∧
    chkTab N (T.ym.getD i []) (yCol τ i (-1 : ZMod p)) = true ∧
    chkTab N (T.e.getD i []) (eCol τ i : ℕ → SV p) = true

/-- Operators looking columns up in the tables. -/
@[expose] def Tabs.ops (T : Tabs) (N : ℕ) (h : T.ok τ p N) : FOps τ p where
  X i c v :=
    if c = 1 then applyC (tabCol (T.x1.getD i []) (xCol τ i 1)) v
    else if c = -1 then applyC (tabCol (T.xm.getD i []) (xCol τ i (-1))) v
    else applyX τ i c v
  Y i c v :=
    if c = 1 then applyC (tabCol (T.y1.getD i []) (yCol τ i 1)) v
    else if c = -1 then applyC (tabCol (T.ym.getD i []) (yCol τ i (-1))) v
    else applyY τ i c v
  E i v := applyC (tabCol (T.e.getD i []) (eCol τ i)) v
  hX := by
    intro i c v
    by_cases h1 : c = 1
    · subst h1
      simp only [if_true]
      exact eval_applyC _ _ (xOp τ (ZMod p) i 1) _ (fun n => (tabCol_spec _ _ N (h i).1 n).trans (xCol_spec τ i 1 n)) v
    · by_cases h2 : c = -1
      · subst h2
        simp only [h1, if_false, if_true]
        exact eval_applyC _ _ (xOp τ (ZMod p) i (-1)) _ (fun n => (tabCol_spec _ _ N (h i).2.1 n).trans (xCol_spec τ i (-1) n)) v
      · simp only [h1, h2, if_false]
        exact toVec_applyX τ i c v
  hY := by
    intro i c v
    by_cases h1 : c = 1
    · subst h1
      simp only [if_true]
      exact eval_applyC _ _ (yOp τ (ZMod p) i 1) _ (fun n => (tabCol_spec _ _ N (h i).2.2.1 n).trans (yCol_spec τ i 1 n)) v
    · by_cases h2 : c = -1
      · subst h2
        simp only [h1, if_false, if_true]
        exact eval_applyC _ _ (yOp τ (ZMod p) i (-1)) _ (fun n => (tabCol_spec _ _ N (h i).2.2.2.1 n).trans (yCol_spec τ i (-1) n)) v
      · simp only [h1, h2, if_false]
        exact toVec_applyY τ i c v
  hE := by
    intro i v
    exact eval_applyC _ _ (infE τ (ZMod p) i) _ (fun n => (tabCol_spec _ _ N (h i).2.2.2.2 n).trans (eCol_spec τ i n)) v

end CFSG.LeanEval.Ore.ExcResidue.RM
