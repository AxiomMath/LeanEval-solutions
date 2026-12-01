module

public import LeanEval.Ore.Lie.PSL.SmallField.Ge4.CycBlk
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Block

public section

namespace CFSG.LeanEval.Ore

open Matrix Polynomial

variable {K : Type*} [Field K]

theorem isCyclicVec_add_scalar {m : ℕ} {N : Matrix (Fin m) (Fin m) K} {v : Fin m → K} (c : K)
    (h : IsCyclicVec N v) : IsCyclicVec (N + c • 1) v := by
  intro x
  obtain ⟨p, hp⟩ := h x
  refine ⟨p.comp (X - C c), ?_⟩
  rw [← hp, Polynomial.aeval_comp]
  congr 2
  simp [Algebra.algebraMap_eq_smul_one]

theorem krylov_strict_lower {m : ℕ} (N : Matrix (Fin (m+1)) (Fin (m+1)) K)
    (hN0 : ∀ i j : Fin (m+1), i ≤ j → N i j = 0)
    (hN1 : ∀ i j : Fin (m+1), (j : ℕ) + 1 = i → N i j ≠ 0) :
    ∀ k : ℕ, (∀ i : Fin (m+1), (i : ℕ) < k → (N ^ k *ᵥ (Pi.single 0 1 : Fin (m+1) → K)) i = 0) ∧
      (∀ h : k < m + 1, (N ^ k *ᵥ (Pi.single 0 1 : Fin (m+1) → K)) ⟨k, h⟩ ≠ 0) := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨ih0, ih1⟩ := ih
    have hw : ∀ i, (N ^ (k+1) *ᵥ (Pi.single 0 1 : Fin (m+1) → K)) i =
        ∑ j, N i j * (N ^ k *ᵥ (Pi.single 0 1 : Fin (m+1) → K)) j := by
      intro i
      rw [pow_succ', ← Matrix.mulVec_mulVec]; rfl
    refine ⟨fun i hi => ?_, fun h => ?_⟩
    · rw [hw]
      refine Finset.sum_eq_zero fun j _ => ?_
      by_cases hji : j < i
      · rw [ih0 j (by omega), mul_zero]
      · rw [hN0 i j (not_lt.1 hji), zero_mul]
    · rw [hw, Finset.sum_eq_single (⟨k, by omega⟩ : Fin (m+1))]
      · exact mul_ne_zero (hN1 _ _ rfl) (ih1 _)
      · intro j _ hj
        have : (j : ℕ) ≠ k := fun h => hj (Fin.ext h)
        by_cases hjk : (j : ℕ) < k
        · rw [ih0 j hjk, mul_zero]
        · rw [hN0 ⟨k+1, h⟩ j (by rw [Fin.le_def]; show k+1 ≤ (j:ℕ); omega), zero_mul]
      · simp

theorem isCyclicVec_lower_const {m : ℕ} (M : Matrix (Fin (m+1)) (Fin (m+1)) K) (c : K)
    (hL : ∀ i j : Fin (m+1), i < j → M i j = 0) (hd : ∀ i, M i i = c)
    (hs : ∀ i j : Fin (m+1), (j : ℕ) + 1 = i → M i j ≠ 0) :
    IsCyclicVec M (Pi.single 0 1) := by
  set N := M - c • (1 : Matrix (Fin (m+1)) (Fin (m+1)) K) with hNdef
  have hN0 : ∀ i j : Fin (m+1), i ≤ j → N i j = 0 := by
    intro i j hij
    rcases hij.lt_or_eq with h | h
    · simp [hNdef, hL i j h, Matrix.one_apply, h.ne]
    · subst h; simp [hNdef, hd]
  have hN1 : ∀ i j : Fin (m+1), (j : ℕ) + 1 = i → N i j ≠ 0 := by
    intro i j h
    have hne : i ≠ j := fun e => by rw [e] at h; omega
    simpa [hNdef, Matrix.one_apply, hne] using hs i j h
  have hk := krylov_strict_lower N hN0 hN1
  have hcyc : IsCyclicVec N (Pi.single 0 1) := by
    apply isCyclicVec_of_isUnit_krylov
    rw [Matrix.isUnit_iff_isUnit_det]
    have htri : (krylovMat N (Pi.single 0 1)).BlockTriangular OrderDual.toDual := by
      intro i j hij
      have hij' : i < j := hij
      simp only [krylovMat, Matrix.of_apply]
      exact (hk j).1 i hij'
    rw [Matrix.det_of_lowerTriangular _ htri]
    refine isUnit_iff_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun i _ => ?_)
    simpa [krylovMat] using (hk i).2 i.2
  have := isCyclicVec_add_scalar c hcyc
  rwa [hNdef, sub_add_cancel] at this

theorem charpoly_lower {m : ℕ} (M : Matrix (Fin m) (Fin m) K)
    (hL : ∀ i j : Fin m, i < j → M i j = 0) :
    M.charpoly = ∏ i, (X - C (M i i)) := by
  rw [← Matrix.charpoly_transpose]
  rw [Matrix.charpoly_of_upperTriangular]
  · simp
  · intro i j hij
    exact hL j i hij

theorem charpoly_upper {m : ℕ} (M : Matrix (Fin m) (Fin m) K)
    (hU : ∀ i j : Fin m, j < i → M i j = 0) :
    M.charpoly = ∏ i, (X - C (M i i)) := by
  rw [Matrix.charpoly_of_upperTriangular]
  intro i j hij
  exact hU i j hij

/-- each diagonal value is either different from all later ones, or constant afterwards -/
@[expose] def PeelOK {n : ℕ} (d : Fin n → K) : Prop :=
  ∀ i, (∀ j, i < j → d j ≠ d i) ∨ (∀ j, i < j → d j = d i)

theorem isCyclicVec_lower : ∀ (m : ℕ) (M : Matrix (Fin (m+1)) (Fin (m+1)) K),
    (∀ i j : Fin (m+1), i < j → M i j = 0) →
    (∀ i j : Fin (m+1), (j : ℕ) + 1 = i → M i j ≠ 0) → PeelOK (fun i => M i i) →
    ∃ v, IsCyclicVec M v := by
  intro m
  induction m with
  | zero =>
    intro M hL hs _
    exact ⟨_, isCyclicVec_lower_const M (M 0 0) hL (fun i => by have : i = 0 := Fin.ext (by have := i.2; show (i:ℕ) = 0; omega); rw [this]) hs⟩
  | succ m ih =>
    intro M hL hs hP
    rcases hP 0 with hd | hc
    · set M' : Matrix (Fin (m+1)) (Fin (m+1)) K := fun i j => M i.succ j.succ with hM'
      obtain ⟨v', hv'⟩ := ih M' (fun i j h => hL _ _ (Fin.succ_lt_succ_iff.2 h))
        (fun i j h => hs _ _ (by simpa using h))
        (fun i => by
          rcases hP i.succ with h | h
          · exact Or.inl fun j hj => by simpa [hM'] using h j.succ (Fin.succ_lt_succ_iff.2 hj)
          · exact Or.inr fun j hj => by simpa [hM'] using h j.succ (Fin.succ_lt_succ_iff.2 hj))
      have hb : M'.charpoly.eval (M 0 0) ≠ 0 := by
        rw [charpoly_lower M' (fun i j h => hL _ _ (Fin.succ_lt_succ_iff.2 h))]
        rw [Polynomial.eval_prod]
        refine Finset.prod_ne_zero_iff.2 fun i _ => ?_
        simp only [eval_sub, eval_X, eval_C, hM']
        exact sub_ne_zero.2 (fun h => hd i.succ (Fin.succ_pos i) h.symm)
      have hM : M = blk (M 0 0) 0 (fun i => M i.succ 0) M' := by
        conv_lhs => rw [eq_blk M]
        refine blk_congr rfl ?_ rfl rfl
        funext j; exact hL 0 j.succ (Fin.succ_pos j)
      obtain ⟨w, hw⟩ := isCyclicVec_blk_lower (M 0 0) (fun i => M i.succ 0) M' v' hv' hb
      exact ⟨w, by rw [hM]; exact hw⟩
    · exact ⟨_, isCyclicVec_lower_const M (M 0 0) hL
        (fun i => by
          rcases (Fin.eq_zero_or_eq_succ i) with h | ⟨j, hj⟩
          · rw [h]
          · rw [hj]; exact hc _ (Fin.succ_pos j)) hs⟩

end CFSG.LeanEval.Ore
