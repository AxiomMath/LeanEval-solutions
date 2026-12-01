module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Module.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Sparse vectors over `ZMod p` (certified executable model, WP3)

`SV p` is a list of `(index, coefficient)` pairs, read as the sum of the corresponding scaled
basis vectors of an arbitrary module (`eval`).  `ins`/`addSV` keep lists sorted and merged, so the
kernel can evaluate long operator words without blow-up; correctness of `eval` never needs
sortedness.
-/

public section

namespace CFSG.LeanEval.Ore.ExcResidue.RM

/-- Sparse vectors over `ZMod p`, stored as association lists sorted by index. -/
abbrev SV (p : ℕ) : Type := List (ℕ × ZMod p)

variable {p : ℕ}

/-- Insert a term into a list sorted by index, merging equal indices and dropping zeros. -/
@[expose] def ins (e : ℕ × ZMod p) : SV p → SV p
  | [] => if e.2 = 0 then [] else [e]
  | (m, t) :: l =>
    if e.1 = m then (if e.2 + t = 0 then l else (m, e.2 + t) :: l)
    else if e.1 < m then (if e.2 = 0 then (m, t) :: l else e :: (m, t) :: l)
    else (m, t) :: ins e l

@[expose] def addSV (u v : SV p) : SV p := u.foldr ins v

@[expose] def smulSV (s : ZMod p) (u : SV p) : SV p := u.map fun e => (e.1, s * e.2)

/-- Apply the operator with columns `col` to a sparse vector. -/
@[expose] def applyC (col : ℕ → SV p) (v : SV p) : SV p :=
  v.foldr (fun e acc => addSV (smulSV e.2 (col e.1)) acc) []

/-- `∑_{k<m} f k`, as sparse vectors. -/
@[expose] def sumR (f : ℕ → SV p) : ℕ → SV p
  | 0 => []
  | m + 1 => addSV (f m) (sumR f m)

section eval

variable {V : Type*} [AddCommGroup V] [Module (ZMod p) V]

/-- The vector of `V` represented by a sparse vector, given the images `b n` of the basis. -/
@[expose] def eval (b : ℕ → V) (v : SV p) : V := (v.map fun e => e.2 • b e.1).sum

@[simp] theorem eval_nil (b : ℕ → V) : eval b ([] : SV p) = 0 := rfl

@[simp] theorem eval_cons (b : ℕ → V) (e : ℕ × ZMod p) (l : SV p) :
    eval b (e :: l) = e.2 • b e.1 + eval b l := by
  simp [eval]

theorem eval_ins (b : ℕ → V) (e : ℕ × ZMod p) (l : SV p) :
    eval b (ins e l) = e.2 • b e.1 + eval b l := by
  induction l with
  | nil =>
    by_cases h : e.2 = 0 <;> simp [ins, h]
  | cons a l ih =>
    obtain ⟨m, t⟩ := a
    obtain ⟨n, s⟩ := e
    simp only [ins]
    by_cases h1 : n = m
    · subst h1
      by_cases h2 : s + t = 0
      · have : s = -t := eq_neg_of_add_eq_zero_left h2
        subst this
        simp [h2]
      · simp [h2, add_smul, add_assoc]
    · by_cases h2 : n < m
      · by_cases h3 : s = 0 <;> simp [h1, h2, h3]
      · simp [h1, h2, ih, add_left_comm]

theorem eval_addSV (b : ℕ → V) (u v : SV p) : eval b (addSV u v) = eval b u + eval b v := by
  induction u with
  | nil => simp [addSV]
  | cons e u ih =>
    have : addSV (e :: u) v = ins e (addSV u v) := rfl
    rw [this, eval_ins, ih]
    simp [add_assoc]

theorem eval_smulSV (b : ℕ → V) (s : ZMod p) (u : SV p) :
    eval b (smulSV s u) = s • eval b u := by
  induction u with
  | nil => simp [smulSV]
  | cons e u ih =>
    have : smulSV s (e :: u) = (e.1, s * e.2) :: smulSV s u := rfl
    rw [this, eval_cons, ih, eval_cons, smul_add, smul_smul]

theorem eval_sumR (b : ℕ → V) (f : ℕ → SV p) (m : ℕ) :
    eval b (sumR f m) = ∑ k ∈ Finset.range m, eval b (f k) := by
  induction m with
  | zero => simp [sumR]
  | succ m ih =>
    rw [sumR, eval_addSV, ih, Finset.sum_range_succ, add_comm]

/-- A linear map is faithfully modelled by its columns. -/
theorem eval_applyC {W : Type*} [AddCommGroup W] [Module (ZMod p) W] (b : ℕ → V) (b' : ℕ → W)
    (f : V →ₗ[ZMod p] W) (col : ℕ → SV p) (hcol : ∀ n, eval b' (col n) = f (b n))
    (v : SV p) : eval b' (applyC col v) = f (eval b v) := by
  induction v with
  | nil => simp [applyC]
  | cons e v ih =>
    have : applyC col (e :: v) = addSV (smulSV e.2 (col e.1)) (applyC col v) := rfl
    rw [this, eval_addSV, eval_smulSV, ih, hcol, eval_cons, map_add, map_smul]

/-- As `eval_applyC`, with the column hypothesis only on indices occurring in `v`. -/
theorem eval_applyC' {W : Type*} [AddCommGroup W] [Module (ZMod p) W] (b : ℕ → V) (b' : ℕ → W)
    (f : V →ₗ[ZMod p] W) (col : ℕ → SV p) (v : SV p)
    (hcol : ∀ e ∈ v, eval b' (col e.1) = f (b e.1)) : eval b' (applyC col v) = f (eval b v) := by
  induction v with
  | nil => simp [applyC]
  | cons e v ih =>
    have : applyC col (e :: v) = addSV (smulSV e.2 (col e.1)) (applyC col v) := rfl
    rw [this, eval_addSV, eval_smulSV, ih (fun x hx => hcol x (List.mem_cons_of_mem _ hx)),
      hcol e (List.mem_cons_self), eval_cons, map_add, map_smul]

theorem ins_idx (e : ℕ × ZMod p) (l : SV p) : ∀ x ∈ ins e l, x.1 = e.1 ∨ ∃ y ∈ l, y.1 = x.1 := by
  induction l with
  | nil =>
    intro x hx
    simp only [ins] at hx
    split_ifs at hx
    · simp at hx
    · simp at hx; exact Or.inl (by rw [hx])
  | cons a l ih =>
    obtain ⟨m, t⟩ := a
    intro x hx
    simp only [ins] at hx
    by_cases h1 : e.1 = m
    · rw [if_pos h1] at hx
      by_cases h2 : e.2 + t = 0
      · rw [if_pos h2] at hx
        exact Or.inr ⟨x, List.mem_cons_of_mem _ hx, rfl⟩
      · rw [if_neg h2] at hx
        rcases List.mem_cons.1 hx with h | h
        · exact Or.inl (by rw [h]; exact h1.symm)
        · exact Or.inr ⟨x, List.mem_cons_of_mem _ h, rfl⟩
    · rw [if_neg h1] at hx
      by_cases h3 : e.1 < m
      · rw [if_pos h3] at hx
        by_cases h4 : e.2 = 0
        · rw [if_pos h4] at hx; exact Or.inr ⟨x, hx, rfl⟩
        · rw [if_neg h4] at hx
          rcases List.mem_cons.1 hx with h | h
          · exact Or.inl (by rw [h])
          · exact Or.inr ⟨x, h, rfl⟩
      · rw [if_neg h3] at hx
        rcases List.mem_cons.1 hx with h | h
        · exact Or.inr ⟨(m, t), List.mem_cons_self, by rw [h]⟩
        · rcases ih x h with h5 | ⟨y, hy, hy2⟩
          · exact Or.inl h5
          · exact Or.inr ⟨y, List.mem_cons_of_mem _ hy, hy2⟩

theorem addSV_idx (u v : SV p) : ∀ x ∈ addSV u v, (∃ y ∈ u, y.1 = x.1) ∨ ∃ y ∈ v, y.1 = x.1 := by
  induction u with
  | nil => intro x hx; exact Or.inr ⟨x, hx, rfl⟩
  | cons e u ih =>
    intro x hx
    have : addSV (e :: u) v = ins e (addSV u v) := rfl
    rw [this] at hx
    rcases ins_idx e _ x hx with h | ⟨y, hy, hy2⟩
    · exact Or.inl ⟨e, List.mem_cons_self, h.symm⟩
    · rcases ih y hy with ⟨z, hz, hz2⟩ | h
      · exact Or.inl ⟨z, List.mem_cons_of_mem _ hz, hz2.trans hy2⟩
      · obtain ⟨z, hz, hz2⟩ := h; exact Or.inr ⟨z, hz, hz2.trans hy2⟩

theorem applyC_idx (col : ℕ → SV p) (N : ℕ) (hc : ∀ n, ∀ x ∈ col n, x.1 < N) (v : SV p) :
    ∀ x ∈ applyC col v, x.1 < N := by
  induction v with
  | nil => intro x hx; simp [applyC] at hx
  | cons e v ih =>
    intro x hx
    have : applyC col (e :: v) = addSV (smulSV e.2 (col e.1)) (applyC col v) := rfl
    rw [this] at hx
    rcases addSV_idx _ _ x hx with ⟨y, hy, hy2⟩ | ⟨y, hy, hy2⟩
    · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
      rw [← hy2]; exact hc e.1 z hz
    · rw [← hy2]; exact ih y hy

end eval

end CFSG.LeanEval.Ore.ExcResidue.RM
