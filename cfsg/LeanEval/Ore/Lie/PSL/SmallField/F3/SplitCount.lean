module

public import LeanEval.Ore.Lie.PSL.SmallField.SplitLin

/-!
Counting over a field with three elements (used for `split_vec3_hi`).
-/

public section

namespace CFSG.LeanEval.Ore.F3

open Matrix Module CFSG.LeanEval.Ore.F2

universe u

variable {K : Type u} [Field K] [Fintype K]

theorem hi_three_eq_zero (hK : Fintype.card K = 3) : (3 : K) = 0 := by
  have := FiniteField.cast_card_eq_zero K
  rw [hK] at this
  simpa using this

theorem one_ne_neg_one3 (hK : Fintype.card K = 3) : (1 : K) ≠ -1 := by
  have h3 := hi_three_eq_zero hK
  intro h
  have h2 : (2 : K) = 0 := by
    have : (1 : K) + 1 = 0 := by nth_rewrite 2 [h]; exact add_neg_cancel _
    simpa [one_add_one_eq_two] using this
  have : (1 : K) = 0 := by
    have e : (3 : K) = 2 + 1 := by norm_num
    rw [e, h2, zero_add] at h3
    exact h3
  exact one_ne_zero this

theorem hi_scalar3 (hK : Fintype.card K = 3) (s : K) : s = 0 ∨ s = 1 ∨ s = -1 := by
  classical
  have h1 := one_ne_neg_one3 hK
  have hc : ({0, 1, -1} : Finset K).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simpa using h1
    · simp [Ne.symm h1, eq_comm]
  have hu : ({0, 1, -1} : Finset K) = Finset.univ :=
    Finset.eq_univ_of_card _ (by rw [hc, hK])
  have : s ∈ ({0, 1, -1} : Finset K) := by rw [hu]; exact Finset.mem_univ _
  simpa using this

theorem natCard_eq_three_pow (hK : Fintype.card K = 3) (V : Type*) [AddCommGroup V] [Module K V]
    [Module.Finite K V] : Nat.card V = 3 ^ finrank K V := by
  rw [Module.natCard_eq_pow_finrank (K := K), Nat.card_eq_fintype_card, hK]

open scoped Classical in
/-- A consistent system of `m` equations in `Fin n → K` has at least `3^(n-m)` solutions. -/
theorem card_solset_ge3 (hK : Fintype.card K = 3) {n m : ℕ} (v : Fin m → Fin n → K) (b : Fin m → K)
    (x0 : Fin n → K) (hx0 : ∀ i, x0 ⬝ᵥ v i = b i) :
    3 ^ (n - m) ≤ (Finset.univ.filter fun x : Fin n → K => ∀ i, x ⬝ᵥ v i = b i).card := by
  classical
  let W : Matrix (Fin m) (Fin n) K := Matrix.of v
  have hker : 3 ^ (n - m) ≤ Nat.card (LinearMap.ker W.mulVecLin) := by
    rw [natCard_eq_three_pow hK]
    apply Nat.pow_le_pow_right (by norm_num)
    have h1 := LinearMap.finrank_range_add_finrank_ker W.mulVecLin
    have h2 : finrank K (LinearMap.range W.mulVecLin) ≤ m := by
      calc finrank K (LinearMap.range W.mulVecLin) ≤ finrank K (Fin m → K) :=
            Submodule.finrank_le _
        _ = m := by simp
    simp only [finrank_fin_fun] at h1
    omega
  refine hker.trans ?_
  have : Nat.card (LinearMap.ker W.mulVecLin) ≤
      Nat.card {x : Fin n → K // ∀ i, x ⬝ᵥ v i = b i} := by
    refine Nat.card_le_card_of_injective
      (fun y => ⟨y.1 + x0, fun i => ?_⟩) ?_
    · have hy := y.2
      rw [LinearMap.mem_ker] at hy
      have := congrFun hy i
      simp only [W, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.of_apply,
        Pi.zero_apply] at this
      rw [add_dotProduct, hx0 i]
      have h2 : y.1 ⬝ᵥ v i = 0 := by simpa [dotProduct, mul_comm] using this
      rw [h2, zero_add]
    · intro y1 y2 h
      apply Subtype.ext
      have := congrArg Subtype.val h
      simpa using this
  refine this.trans ?_
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

open scoped Classical in
/-- number of `x ∈ S` with `c ⬝ᵥ x = 1` is at most a third of `|S|`. -/
theorem third_card (hK : Fintype.card K = 3) {n : ℕ} (S : Submodule K (Fin n → K))
    (c : Fin n → K) :
    3 * (Finset.univ.filter fun x : Fin n → K => x ∈ S ∧ c ⬝ᵥ x = 1).card ≤
      3 ^ finrank K S := by
  set F1 := Finset.univ.filter fun x : Fin n → K => x ∈ S ∧ c ⬝ᵥ x = 1 with hF1
  set F0 := Finset.univ.filter fun x : Fin n → K => x ∈ S ∧ c ⬝ᵥ x = 0 with hF0
  set F2 := Finset.univ.filter fun x : Fin n → K => x ∈ S ∧ c ⬝ᵥ x = -1 with hF2
  have hc : (Finset.univ.filter fun x : Fin n → K => x ∈ S).card = 3 ^ finrank K S := by
    rw [← natCard_eq_three_pow hK, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have h1ne := one_ne_neg_one3 hK
  have hsplit : (Finset.univ.filter fun x : Fin n → K => x ∈ S).card =
      F0.card + F1.card + F2.card := by
    rw [← Finset.card_union_of_disjoint, ← Finset.card_union_of_disjoint]
    · congr 1
      ext x
      simp only [hF1, hF0, hF2, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      constructor
      · intro hx
        rcases hi_scalar3 hK (c ⬝ᵥ x) with h | h | h
        · exact Or.inl (Or.inl ⟨hx, h⟩)
        · exact Or.inl (Or.inr ⟨hx, h⟩)
        · exact Or.inr ⟨hx, h⟩
      · rintro ((h | h) | h) <;> exact h.1
    · rw [Finset.disjoint_union_left, Finset.disjoint_filter, Finset.disjoint_filter]
      constructor
      · intro x _ h1 h2
        have := h2.2.symm.trans h1.2
        exact one_ne_zero (neg_eq_zero.1 this)
      · intro x _ h1 h2
        exact h1ne (h1.2.symm.trans h2.2)
    · rw [Finset.disjoint_filter]
      intro x _ h1 h2
      exact zero_ne_one (h1.2.symm.trans h2.2)
  have hle0 : F1.card ≤ F0.card := by
    rcases F1.eq_empty_or_nonempty with h | ⟨s0, hs0⟩
    · rw [h]; simp
    · refine Finset.card_le_card_of_injOn (fun x => x - s0) ?_ ?_
      · intro x hx
        simp only [hF1, hF0, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq,
          Finset.mem_filter] at hx hs0 ⊢
        refine ⟨S.sub_mem hx.1 hs0.1, ?_⟩
        rw [dotProduct_sub, hx.2, hs0.2, sub_self]
      · intro x _ y _ h
        simpa using h
  have hle2 : F1.card ≤ F2.card := by
    refine Finset.card_le_card_of_injOn (fun x => -x) ?_ ?_
    · intro x hx
      simp only [hF1, hF2, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq,
        Finset.mem_filter] at hx ⊢
      refine ⟨S.neg_mem hx.1, ?_⟩
      rw [dotProduct_neg, hx.2]
    · intro x _ y _ h
      simpa using h
  omega

end CFSG.LeanEval.Ore.F3
