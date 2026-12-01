module

public import LeanEval.Ore.Sporadic.HNCls.Eval
public import LeanEval.Ore.Sporadic.HNCls.Data
public import LeanEval.Ore.Sporadic.ONan.K.Abs2

/-!
# HN, the block `C(2A)`: words in `a0, a1`, in `k1, k2`, and base-point equality of words
-/

public section

namespace CFSG.LeanEval.Ore.HNC2A

open CFSG.LeanEval.Ore.HNCls _root_.Ore.HNFix CFSG.Sporadic.HNSchreier

/-- the inverse word -/
@[expose] def wInv (w : List ℕ) : List ℕ := w.reverse.map fun l => l ^^^ 1

theorem wordPerm_append (u v : List ℕ) : wordPerm (u ++ v) = wordPerm u * wordPerm v := by
  simp [wordPerm, List.map_append, List.prod_append]

theorem letter_xor {l : ℕ} (hl : l < 4) : letter (l ^^^ 1) = (letter l)⁻¹ := by
  interval_cases l
  · show letter 1 = (letter 0)⁻¹; rfl
  · show letter 0 = (letter 1)⁻¹; show a0 = (a0⁻¹)⁻¹; rw [inv_inv]
  · show letter 3 = (letter 2)⁻¹; rfl
  · show letter 2 = (letter 3)⁻¹; show a1 = (a1⁻¹)⁻¹; rw [inv_inv]

theorem wordPerm_wInv {w : List ℕ} (hw : ∀ l ∈ w, l < 4) : wordPerm (wInv w) = (wordPerm w)⁻¹ := by
  induction w with
  | nil => simp [wInv, wordPerm]
  | cons l w ih =>
    have hl : l < 4 := hw l List.mem_cons_self
    have ih' := ih fun x hx => hw x (List.mem_cons_of_mem _ hx)
    have e : wInv (l :: w) = wInv w ++ [l ^^^ 1] := by simp [wInv]
    rw [e, wordPerm_append, ih']
    simp [wordPerm, letter_xor hl, mul_inv_rev]

theorem wInv_lt {w : List ℕ} (hw : ∀ l ∈ w, l < 4) : ∀ l ∈ wInv w, l < 4 := by
  intro l hl
  simp only [wInv, List.mem_map, List.mem_reverse] at hl
  obtain ⟨x, hx, rfl⟩ := hl
  have := hw x hx
  interval_cases x <;> decide

/-- generators of `Kp`: ATLAS `max2` outputs as words in `a0, a1` -/
@[expose] def k1w : List ℕ := [0, 2, 0, 2, 0, 2, 2, 0, 3, 3, 1, 3, 1, 3, 1]
@[expose] def k2w : List ℕ :=
  [3, 1, 3, 3, 1, 3, 1, 3, 1, 3, 1, 3, 3, 1, 2, 0, 2, 0, 2, 0, 2, 2, 0, 2, 0, 2, 0, 2, 0, 2, 2, 0, 2]

/-- the letter `0,1,2,3 = k1, k2, k1⁻¹, k2⁻¹` (the encoding of `evalG a b`) as a word in `a0, a1` -/
@[expose] def kLet (l : ℕ) : List ℕ :=
  if l = 0 then k1w else if l = 1 then k2w else if l = 2 then wInv k1w else wInv k2w

/-- a word in `k1, k2` (letters `0,1,2,3 = k1, k2, k1⁻¹, k2⁻¹`) expanded to a word in `a0, a1` -/
@[expose] def kExp (W : List ℕ) : List ℕ := (W.map kLet).flatten

theorem k1w_lt : ∀ l ∈ k1w, l < 4 := by decide
theorem k2w_lt : ∀ l ∈ k2w, l < 4 := by decide

theorem kLet_lt (l : ℕ) : ∀ x ∈ kLet l, x < 4 := by
  unfold kLet
  split_ifs
  · exact k1w_lt
  · exact k2w_lt
  · exact wInv_lt k1w_lt
  · exact wInv_lt k2w_lt

theorem kExp_lt (W : List ℕ) : ∀ x ∈ kExp W, x < 4 := by
  intro x hx
  simp only [kExp, List.mem_flatten, List.mem_map] at hx
  obtain ⟨_, ⟨l, -, rfl⟩, hx⟩ := hx
  exact kLet_lt l x hx

/-- the generators as permutations -/
@[expose] noncomputable def k1p : Equiv.Perm X := wordPerm k1w
@[expose] noncomputable def k2p : Equiv.Perm X := wordPerm k2w

/-- evaluation of a word in the generators `a b` (letters `0,1,2,3 = a, b, a⁻¹, b⁻¹`) -/
@[expose] def evalG {M : Type*} [Group M] (a b : M) (W : List ℕ) : M :=
  (W.map fun l => if l = 0 then a else if l = 1 then b else if l = 2 then a⁻¹ else b⁻¹).prod

theorem wordPerm_kExp (W : List ℕ) : wordPerm (kExp W) = evalG k1p k2p W := by
  induction W with
  | nil => simp [kExp, wordPerm, evalG]
  | cons l W ih =>
    have e : kExp (l :: W) = kLet l ++ kExp W := by simp [kExp]
    rw [e, wordPerm_append, ih]
    have : evalG k1p k2p (l :: W) = (if l = 0 then k1p else if l = 1 then k2p else
        if l = 2 then k1p⁻¹ else k2p⁻¹) * evalG k1p k2p W := by simp [evalG]
    rw [this]
    refine congrArg (· * evalG k1p k2p W) ?_
    unfold kLet
    by_cases h0 : l = 0
    · simp [h0, k1p]
    by_cases h1 : l = 1
    · simp [h1, k2p]
    by_cases h2 : l = 2
    · simp [h2, k1p, wordPerm_wInv k1w_lt]
    · simp [h0, h1, h2, k2p, wordPerm_wInv k2w_lt]

theorem evalG_mem_closure {G : Type*} [Group G] (a b : G) (W : List ℕ) :
    evalG a b W ∈ Subgroup.closure ({a, b} : Set G) := by
  induction W with
  | nil => exact Subgroup.one_mem _
  | cons l W ih =>
    unfold evalG at *
    simp only [List.map_cons, List.prod_cons]
    refine Subgroup.mul_mem _ ?_ ih
    have hA : a ∈ Subgroup.closure ({a, b} : Set G) := Subgroup.subset_closure (Or.inl rfl)
    have hB : b ∈ Subgroup.closure ({a, b} : Set G) := Subgroup.subset_closure (Or.inr rfl)
    split_ifs
    · exact hA
    · exact hB
    · exact Subgroup.inv_mem _ hA
    · exact Subgroup.inv_mem _ hB

theorem evalG_append {G : Type*} [Group G] (a b : G) (u v : List ℕ) :
    evalG a b (u ++ v) = evalG a b u * evalG a b v := by
  simp [evalG, List.map_append, List.prod_append]

/-- equality of two words, from equality at the 22 base points -/
theorem wordPerm_eq_of_all (u v : List ℕ) (hu : ∀ l ∈ u, l < 4) (hv : ∀ l ∈ v, l < 4)
    (h : CFSG.Sporadic.HNSchreier.Data.baseList.all (fun b => evalW u b == evalW v b) = true) :
    wordPerm u = wordPerm v :=
  wordPerm_eq_of_eval u v hu hv fun k => by
    have := List.all_eq_true.1 h _ (baseX_mem_baseList k)
    simpa using this

end CFSG.LeanEval.Ore.HNC2A
