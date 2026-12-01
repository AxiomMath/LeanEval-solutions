module

public import LeanEval.Ore.Lie.POmegaOdd.Weak
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# `∧²s` acts on alternating matrices by `Y ↦ s Y sᵀ`
-/

public section

namespace CFSG.LeanEval.Ore

open Matrix

variable {n : ℕ} {K : Type} [Field K]

theorem compound2_mulVec (S Y : Matrix (Fin n) (Fin n) K) (hY : ∀ i j, Y i j = - Y j i)
    (hd : ∀ i, Y i i = 0) (a b : Fin n) (hab : a < b) :
    (compound2 S *ᵥ (fun p : Pair n => Y p.1.1 p.1.2)) ⟨(a, b), hab⟩ = (S * Y * Sᵀ) a b := by
  set T : Fin n × Fin n → K := fun x => S a x.1 * S b x.2 * Y x.1 x.2 with hT
  have hR : (S * Y * Sᵀ) a b = ∑ x : Fin n × Fin n, T x := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, hT, Fintype.sum_prod_type, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hL : (compound2 S *ᵥ (fun p : Pair n => Y p.1.1 p.1.2)) ⟨(a, b), hab⟩ =
      ∑ p : Pair n, (T p.1 + T p.1.swap) := by
    simp only [Matrix.mulVec, dotProduct, compound2, hT]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [Prod.fst_swap, Prod.snd_swap, hY p.1.2 p.1.1]
    ring
  rw [hR, hL]
  have h1 : ∑ p : Pair n, (T p.1 + T p.1.swap) =
      ∑ x ∈ Finset.univ.filter (fun x : Fin n × Fin n => x.1 < x.2), (T x + T x.swap) :=
    (Finset.sum_subtype (Finset.univ.filter (fun x : Fin n × Fin n => x.1 < x.2))
      (by simp) (fun x => T x + T x.swap)).symm
  rw [h1, Finset.sum_add_distrib]
  have h2 : ∑ x ∈ Finset.univ.filter (fun x : Fin n × Fin n => x.1 < x.2), T x.swap =
      ∑ x ∈ Finset.univ.filter (fun x : Fin n × Fin n => x.2 < x.1), T x := by
    refine Finset.sum_equiv (Equiv.prodComm _ _) (by simp) (by simp)
  rw [h2]
  have h3 : ∑ x : Fin n × Fin n, T x =
      ∑ x ∈ Finset.univ.filter (fun x : Fin n × Fin n => x.1 < x.2), T x +
      ∑ x ∈ Finset.univ.filter (fun x : Fin n × Fin n => x.2 < x.1), T x +
      ∑ x ∈ Finset.univ.filter (fun x : Fin n × Fin n => x.1 = x.2), T x := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : Fin n × Fin n => x.1 < x.2) T]
    have hs : Finset.univ.filter (fun x : Fin n × Fin n => ¬ x.1 < x.2) =
        Finset.univ.filter (fun x : Fin n × Fin n => x.2 < x.1) ∪
          Finset.univ.filter (fun x : Fin n × Fin n => x.1 = x.2) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      rcases lt_trichotomy x.1 x.2 with h | h | h
      · simp [h, not_lt.2 h.le, h.ne, not_lt.2 h.le]
      · simp [h]
      · simp [h, not_lt.2 h.le, h.ne']
    rw [hs, Finset.sum_union, add_assoc]
    exact Finset.disjoint_filter.2 (fun x _ h1 h2 => by rw [h2] at h1; exact lt_irrefl _ h1)
  have h4 : ∑ x ∈ Finset.univ.filter (fun x : Fin n × Fin n => x.1 = x.2), T x = 0 := by
    refine Finset.sum_eq_zero fun x hx => ?_
    have : x.1 = x.2 := (Finset.mem_filter.1 hx).2
    simp only [hT]
    rw [← this, hd, mul_zero]
  rw [h3, h4, add_zero]

theorem alt_fixed_zero (S Y : Matrix (Fin n) (Fin n) K) (hW : (compound2 S - 1).det ≠ 0)
    (hY : ∀ i j, Y i j = - Y j i) (hd : ∀ i, Y i i = 0) (hfix : S * Y * Sᵀ = Y) : Y = 0 := by
  have h0 : (compound2 S - 1) *ᵥ (fun p : Pair n => Y p.1.1 p.1.2) = 0 := by
    funext p
    obtain ⟨⟨a, b⟩, hab⟩ := p
    rw [Matrix.sub_mulVec, Matrix.one_mulVec]
    simp only [Pi.sub_apply, Pi.zero_apply]
    have := compound2_mulVec S Y hY hd a b hab
    rw [this, hfix]; simp
  have hy0 := Matrix.eq_zero_of_mulVec_eq_zero hW h0
  ext a b
  rcases lt_trichotomy a b with h | h | h
  · exact congrFun hy0 ⟨(a, b), h⟩
  · subst h; simpa using hd a
  · have := congrFun hy0 ⟨(b, a), h⟩
    simp only [Pi.zero_apply] at this
    rw [hY a b, this]; simp

theorem compound2_transpose (S : Matrix (Fin n) (Fin n) K) : compound2 Sᵀ = (compound2 S)ᵀ := by
  ext a b
  simp only [compound2, Matrix.transpose_apply]
  ring

theorem weak_transpose {S : Matrix (Fin n) (Fin n) K} (h : (compound2 S - 1).det ≠ 0) :
    (compound2 Sᵀ - 1).det ≠ 0 := by
  rw [compound2_transpose, ← Matrix.transpose_one, ← Matrix.transpose_sub, Matrix.det_transpose]
  exact h

/-- `S Y Sᵀ` has zero diagonal when `Y` is alternating (any characteristic). -/
theorem conj_alt_diag (S Y : Matrix (Fin n) (Fin n) K) (hY : ∀ i j, Y i j = - Y j i)
    (hd : ∀ i, Y i i = 0) (a : Fin n) : (S * Y * Sᵀ) a a = 0 := by
  set T : Fin n × Fin n → K := fun x => S a x.1 * S a x.2 * Y x.1 x.2 with hT
  have hR : (S * Y * Sᵀ) a a = ∑ x : Fin n × Fin n, T x := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, hT, Fintype.sum_prod_type, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have h2 : ∑ x ∈ Finset.univ.filter (fun x : Fin n × Fin n => x.1 < x.2), T x.swap =
      ∑ x ∈ Finset.univ.filter (fun x : Fin n × Fin n => x.2 < x.1), T x := by
    refine Finset.sum_equiv (Equiv.prodComm _ _) (by simp) (by simp)
  have h3 : ∑ x : Fin n × Fin n, T x =
      ∑ x ∈ Finset.univ.filter (fun x : Fin n × Fin n => x.1 < x.2), T x +
      ∑ x ∈ Finset.univ.filter (fun x : Fin n × Fin n => x.2 < x.1), T x +
      ∑ x ∈ Finset.univ.filter (fun x : Fin n × Fin n => x.1 = x.2), T x := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : Fin n × Fin n => x.1 < x.2) T]
    have hs : Finset.univ.filter (fun x : Fin n × Fin n => ¬ x.1 < x.2) =
        Finset.univ.filter (fun x : Fin n × Fin n => x.2 < x.1) ∪
          Finset.univ.filter (fun x : Fin n × Fin n => x.1 = x.2) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      rcases lt_trichotomy x.1 x.2 with h | h | h
      · simp [h, not_lt.2 h.le, h.ne, not_lt.2 h.le]
      · simp [h]
      · simp [h, not_lt.2 h.le, h.ne']
    rw [hs, Finset.sum_union, add_assoc]
    exact Finset.disjoint_filter.2 (fun x _ h1 h2 => by rw [h2] at h1; exact lt_irrefl _ h1)
  have h4 : ∑ x ∈ Finset.univ.filter (fun x : Fin n × Fin n => x.1 = x.2), T x = 0 := by
    refine Finset.sum_eq_zero fun x hx => ?_
    have : x.1 = x.2 := (Finset.mem_filter.1 hx).2
    simp only [hT]
    rw [← this, hd, mul_zero]
  have h5 : ∑ x ∈ Finset.univ.filter (fun x : Fin n × Fin n => x.1 < x.2), T x.swap =
      - ∑ x ∈ Finset.univ.filter (fun x : Fin n × Fin n => x.1 < x.2), T x := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [hT, Prod.fst_swap, Prod.snd_swap, hY x.2 x.1]
    ring
  rw [hR, h3, h4, ← h2, h5]
  ring

end CFSG.LeanEval.Ore