module

public import LeanEval.Ore.Lie.PSL.SmallField.Ge4.CycTri

public section

namespace CFSG.LeanEval.Ore

open Matrix Polynomial

variable {K : Type*} [Field K]

theorem aeval_submatrix_equiv {m : ℕ} (σ : Fin m ≃ Fin m) (M : Matrix (Fin m) (Fin m) K) (p : K[X]) :
    aeval (M.submatrix σ σ) p = (aeval M p).submatrix σ σ := by
  have hpow : ∀ k : ℕ, (M.submatrix σ σ) ^ k = (M ^ k).submatrix σ σ := by
    intro k
    induction k with
    | zero => ext i j; simp [Matrix.one_apply]
    | succ k ih => rw [pow_succ, ih, pow_succ, Matrix.submatrix_mul_equiv]
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq]; rfl
  | monomial k a =>
    simp only [aeval_monomial, hpow, Algebra.algebraMap_eq_smul_one]
    ext i j
    simp [Matrix.one_apply, Matrix.smul_apply]

theorem isCyclicVec_submatrix {m : ℕ} (σ : Fin m ≃ Fin m) {M : Matrix (Fin m) (Fin m) K}
    {v : Fin m → K} (h : IsCyclicVec M v) : IsCyclicVec (M.submatrix σ σ) (v ∘ σ) := by
  intro x
  obtain ⟨p, hp⟩ := h (x ∘ σ.symm)
  refine ⟨p, ?_⟩
  have e : (v ∘ σ) ∘ σ.symm = v := by ext i; simp
  rw [aeval_submatrix_equiv, Matrix.submatrix_mulVec_equiv, e, hp]
  ext i; simp

theorem isCyclicVec_upper_const {m : ℕ} (M : Matrix (Fin (m+1)) (Fin (m+1)) K) (c : K)
    (hU : ∀ i j : Fin (m+1), j < i → M i j = 0) (hd : ∀ i, M i i = c)
    (hs : ∀ i j : Fin (m+1), (i : ℕ) + 1 = j → M i j ≠ 0) :
    ∃ v, IsCyclicVec M v := by
  have hlow := isCyclicVec_lower_const (M.submatrix Fin.rev Fin.rev) c
    (fun i j h => hU _ _ (Fin.rev_lt_rev.2 h)) (fun i => hd _)
    (fun i j h => hs _ _ (by rw [Fin.val_rev, Fin.val_rev]; omega))
  have := isCyclicVec_submatrix (Fin.revPerm) hlow
  have e : (M.submatrix Fin.rev Fin.rev).submatrix (Fin.revPerm : Fin (m+1) → Fin (m+1))
      (Fin.revPerm : Fin (m+1) → Fin (m+1)) = M := by ext i j; simp
  rw [e] at this
  exact ⟨_, this⟩

theorem isCyclicVec_upper : ∀ (m : ℕ) (M : Matrix (Fin (m+1)) (Fin (m+1)) K),
    (∀ i j : Fin (m+1), j < i → M i j = 0) →
    (∀ i j : Fin (m+1), (i : ℕ) + 1 = j → M i j ≠ 0) → PeelOK (fun i => M i i) →
    ∃ v, IsCyclicVec M v := by
  intro m
  induction m with
  | zero =>
    intro M hU hs _
    exact isCyclicVec_upper_const M (M 0 0) hU
      (fun i => by have : i = 0 := Fin.ext (by have := i.2; show (i:ℕ) = 0; omega); rw [this]) hs
  | succ m ih =>
    intro M hU hs hP
    rcases hP 0 with hd | hc
    · set M' : Matrix (Fin (m+1)) (Fin (m+1)) K := fun i j => M i.succ j.succ with hM'
      obtain ⟨v', hv'⟩ := ih M' (fun i j h => hU _ _ (Fin.succ_lt_succ_iff.2 h))
        (fun i j h => hs _ _ (by simpa using h))
        (fun i => by
          rcases hP i.succ with h | h
          · exact Or.inl fun j hj => by simpa [hM'] using h j.succ (Fin.succ_lt_succ_iff.2 hj)
          · exact Or.inr fun j hj => by simpa [hM'] using h j.succ (Fin.succ_lt_succ_iff.2 hj))
      have hb : M'.charpoly.eval (M 0 0) ≠ 0 := by
        rw [charpoly_upper M' (fun i j h => hU _ _ (Fin.succ_lt_succ_iff.2 h))]
        rw [Polynomial.eval_prod]
        refine Finset.prod_ne_zero_iff.2 fun i _ => ?_
        simp only [eval_sub, eval_X, eval_C, hM']
        exact sub_ne_zero.2 (fun h => hd i.succ (Fin.succ_pos i) h.symm)
      have hM : M = blk (M 0 0) (fun j => M 0 j.succ) 0 M' := by
        conv_lhs => rw [eq_blk M]
        refine blk_congr rfl rfl ?_ rfl
        funext j; exact hU j.succ 0 (Fin.succ_pos j)
      obtain ⟨w, hw⟩ := isCyclicVec_blk_upper (M 0 0) (fun j => M 0 j.succ) M' v' hv' hb
      exact ⟨w, by rw [hM]; exact hw⟩
    · exact isCyclicVec_upper_const M (M 0 0) hU
        (fun i => by
          rcases (Fin.eq_zero_or_eq_succ i) with h | ⟨j, hj⟩
          · rw [h]
          · rw [hj]; exact hc _ (Fin.succ_pos j)) hs

end CFSG.LeanEval.Ore
