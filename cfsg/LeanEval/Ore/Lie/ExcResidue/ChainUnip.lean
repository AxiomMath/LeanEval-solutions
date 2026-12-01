module

public import LeanEval.Ore.Lie.ExcResidue.WeylFlip
public import LeanEval.Ore.Lie.ExcSmall.LevSLReg

/-!
# The Coxeter-type regular unipotent `S = tv₀₁ tv₁₂ ⋯ tv_{m-1,m}` of `SL_{m+1}(K)`

`S` is the upper unitriangular all-ones matrix, hence a regular unipotent.  In characteristic 2,
`flip S = S⁻¹`, so the reality element of `WeylFlip` inverts `π S`.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.ExcResidue

open Matrix CFSG.LeanEval.Ore CFSG.LeanEval.Ore.ExcSmall

variable {K : Type} [Field K]

/-- the pair `(a, a+1)` in `Fin (m+1)`. -/
@[expose] def chainPair (m a : ℕ) : Fin (m + 1) × Fin (m + 1) := (Fin.ofNat (m + 1) a, Fin.ofNat (m + 1) (a + 1))

/-- the word `[(0,1), (1,2), …, (m-1,m)]` -/
@[expose] def chainWord (m : ℕ) : List (Fin (m + 1) × Fin (m + 1)) := (List.range m).map (chainPair m)

theorem twProd_append (m : ℕ) (l₁ l₂ : List (Fin (m + 1) × Fin (m + 1))) :
    twProd K m (l₁ ++ l₂) = twProd K m l₁ * twProd K m l₂ := by
  simp [twProd]

theorem coe_tv_chain (m a : ℕ) (ha : a < m) :
    ((tv K m (chainPair m a).1 (chainPair m a).2 : Matrix.SpecialLinearGroup (Fin (m + 1)) K) :
      Matrix (Fin (m + 1)) (Fin (m + 1)) K) =
      1 + Matrix.single (Fin.ofNat (m + 1) a) (Fin.ofNat (m + 1) (a + 1)) (1 : K) := by
  have hne : (chainPair m a).1 ≠ (chainPair m a).2 := by
    intro h
    have := congrArg Fin.val h
    simp only [chainPair, Fin.val_ofNat] at this
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
    omega
  simp only [tv, dif_neg hne]
  rfl


theorem sum_single_aux {n : ℕ} (A B j : Fin n) (f : Fin n → K) :
    (∑ l, f l * (if A = l ∧ B = j then (1 : K) else 0)) = if B = j then f A else 0 := by
  by_cases hb : B = j
  · simp [hb]
  · simp [hb]

theorem chain_prefix (m : ℕ) : ∀ k, k ≤ m →
    ((twProd K m ((List.range k).map (chainPair m)) : Matrix.SpecialLinearGroup (Fin (m + 1)) K) :
      Matrix (Fin (m + 1)) (Fin (m + 1)) K) =
      Matrix.of fun i j => if i = j ∨ (i.val ≤ j.val ∧ j.val ≤ k) then 1 else 0 := by
  intro k
  induction k with
  | zero =>
    intro _
    have h0 : twProd K m [] = 1 := by simp [twProd]
    rw [List.range_zero, List.map_nil, h0, Matrix.SpecialLinearGroup.coe_one]
    ext i j
    simp only [Matrix.one_apply, Matrix.of_apply]
    by_cases h : i = j
    · simp [h]
    · have h' : ¬ (i = j ∨ (i.val ≤ j.val ∧ j.val ≤ 0)) := by
        rintro (e | ⟨a, b⟩)
        · exact h e
        · exact h (Fin.ext (by omega))
      rw [if_neg h, if_neg h']
  | succ k ih =>
    intro hk
    rw [List.range_succ, List.map_append, twProd_append, List.map_cons, List.map_nil]
    have h1 : twProd K m [chainPair m k] = tv K m (chainPair m k).1 (chainPair m k).2 := by
      simp [twProd]
    rw [h1, Matrix.SpecialLinearGroup.coe_mul, ih (by omega), coe_tv_chain m k (by omega)]
    ext i j
    simp only [Matrix.mul_add, Matrix.mul_one, Matrix.add_apply, Matrix.of_apply]
    have hA : (Fin.ofNat (m + 1) k).val = k := by
      rw [Fin.val_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hB : (Fin.ofNat (m + 1) (k + 1)).val = k + 1 := by
      rw [Fin.val_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [Matrix.mul_apply]
    simp only [Matrix.single_apply, Matrix.of_apply]
    rw [sum_single_aux]
    simp only [Fin.ext_iff, hA, hB]
    split_ifs <;> first | rfl | (exfalso; omega) | norm_num

theorem tv_mul_self [CharP K 2] (m : ℕ) (i k : Fin (m + 1)) :
    tv K m i k * tv K m i k = 1 := by
  by_cases h : i = k
  · simp [tv, h]
  · simp only [tv, dif_neg h]
    rw [← Matrix.SpecialLinearGroup.transvection_add, CharTwo.add_self_eq_zero]
    apply Subtype.ext
    simp [Matrix.SpecialLinearGroup.transvection]

theorem twProd_append_reverse [CharP K 2] (m : ℕ) :
    ∀ l : List (Fin (m + 1) × Fin (m + 1)), twProd K m (l ++ l.reverse) = (1 : Matrix.SpecialLinearGroup (Fin (m + 1)) K) := by
  intro l
  induction l with
  | nil => simp [twProd]
  | cons a l ih =>
    have e : (a :: l) ++ (a :: l).reverse = a :: ((l ++ l.reverse) ++ [a]) := by simp
    rw [e]
    have h1 : twProd K m (a :: ((l ++ l.reverse) ++ [a])) =
        tv K m a.1 a.2 * (twProd K m (l ++ l.reverse) * tv K m a.1 a.2) := by
      simp [twProd, List.map_append, mul_assoc]
    rw [h1, ih, one_mul, tv_mul_self]

theorem twFlip_chainWord (m : ℕ) : twFlip (chainWord m) = (chainWord m).reverse := by
  apply List.ext_getElem
  · simp [twFlip, chainWord]
  · intro a h1 h2
    have ha : a < m := by simpa [twFlip, chainWord] using h1
    simp only [twFlip, chainWord, List.getElem_map, List.getElem_reverse, List.length_range,
      List.getElem_range, List.length_map, chainPair]
    refine Prod.ext ?_ ?_
    · apply Fin.ext
      simp only [Fin.val_rev, Fin.val_ofNat]
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
    · apply Fin.ext
      simp only [Fin.val_rev, Fin.val_ofNat]
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      omega

theorem chain_mul_flip [CharP K 2] (m : ℕ) :
    twProd K m (chainWord m) * twProd K m (twFlip (chainWord m)) =
      (1 : Matrix.SpecialLinearGroup (Fin (m + 1)) K) := by
  rw [twFlip_chainWord, ← twProd_append, twProd_append_reverse]

theorem chain_isRegUnip (m : ℕ) :
    IsRegUnip ((twProd K m (chainWord m) : Matrix.SpecialLinearGroup (Fin (m + 1)) K) :
      Matrix (Fin (m + 1)) (Fin (m + 1)) K) := by
  have h := chain_prefix (K := K) m m le_rfl
  rw [chainWord, h]
  apply isRegUnip_of_regUpper
  refine ⟨fun i j hij => ?_, fun i => ?_, fun i j hij => ?_⟩
  · have : ¬ (i = j ∨ (i.val ≤ j.val ∧ j.val ≤ m)) := by
      rintro (e | ⟨a, b⟩)
      · subst e; exact lt_irrefl _ hij
      · exact absurd hij (not_lt.2 (by omega))
    simp only [Matrix.of_apply]; rw [if_neg this]
  · simp
  · have : i = j ∨ (i.val ≤ j.val ∧ j.val ≤ m) := Or.inr ⟨by omega, by omega⟩
    simp only [Matrix.of_apply]; rw [if_pos this]; exact one_ne_zero

end CFSG.LeanEval.Ore.ExcResidue
