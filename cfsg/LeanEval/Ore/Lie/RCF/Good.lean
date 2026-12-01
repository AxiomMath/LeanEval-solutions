module

public import LeanEval.Ore.Lie.RCF.Def
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Pi

/-!
# Rational canonical form: the `Good` predicate

`Good g`: in suitable `K`-linear coordinates the endomorphism `g` is a block-diagonal matrix of companion matrices.  This file proves closure properties (`Good.congr`, `Good.prod`, block-sum compatibility `mulVec_append`) and that `Good` holds on subsingleton modules.
-/

public section

namespace CFSG.LeanEval.Ore.RCF

open Matrix

variable {K : Type*} [Field K]

theorem bdEntry_eq_zero (L : List (List K)) (a b : ℕ)
    (h : (L.map List.length).sum ≤ a ∨ (L.map List.length).sum ≤ b) : bdEntry L a b = 0 := by
  induction L generalizing a b with
  | nil => simp [bdEntry]
  | cons c L ih =>
    simp only [List.map_cons, List.sum_cons] at h
    simp only [bdEntry]
    split_ifs with h1 h2
    · omega
    · exact ih _ _ (by omega)
    · rfl

theorem bdEntry_append (L1 L2 : List (List K)) (a b : ℕ) :
    bdEntry (L1 ++ L2) a b =
      if a < (L1.map List.length).sum ∧ b < (L1.map List.length).sum then bdEntry L1 a b
      else if (L1.map List.length).sum ≤ a ∧ (L1.map List.length).sum ≤ b then
        bdEntry L2 (a - (L1.map List.length).sum) (b - (L1.map List.length).sum) else 0 := by
  induction L1 generalizing a b with
  | nil => simp [bdEntry]
  | cons c L ih =>
    simp only [List.cons_append, bdEntry, List.map_cons, List.sum_cons]
    by_cases h1 : a < c.length ∧ b < c.length
    · have : a < c.length + (L.map List.length).sum ∧ b < c.length + (L.map List.length).sum := by omega
      simp [h1, this]
    · by_cases h2 : c.length ≤ a ∧ c.length ≤ b
      · simp only [if_neg h1, if_pos h2]
        rw [ih]
        by_cases h3 : a - c.length < (L.map List.length).sum ∧ b - c.length < (L.map List.length).sum
        · have h4 : a < c.length + (L.map List.length).sum ∧ b < c.length + (L.map List.length).sum := by omega
          rw [if_pos h3, if_pos h4]
        · rw [if_neg h3]
          have h4 : ¬ (a < c.length + (L.map List.length).sum ∧ b < c.length + (L.map List.length).sum) := by omega
          rw [if_neg h4]
          by_cases h5 : (L.map List.length).sum ≤ a - c.length ∧ (L.map List.length).sum ≤ b - c.length
          · have h6 : c.length + (L.map List.length).sum ≤ a ∧ c.length + (L.map List.length).sum ≤ b := by omega
            rw [if_pos h5, if_pos h6]
            congr 1 <;> omega
          · have h6 : ¬ (c.length + (L.map List.length).sum ≤ a ∧ c.length + (L.map List.length).sum ≤ b) := by omega
            rw [if_neg h5, if_neg h6]
      · simp only [if_neg h1, if_neg h2]
        split_ifs <;> first | rfl | omega


section Good

variable {N N' : Type*} [AddCommGroup N] [Module K N] [AddCommGroup N'] [Module K N']

/-- `g` is, in some `K`-linear coordinates, a block-diagonal of companion matrices. -/
@[expose] def Good (g : N →ₗ[K] N) : Prop :=
  ∃ (L : List (List K)) (n : ℕ), (∀ c ∈ L, c ≠ []) ∧ (L.map List.length).sum = n ∧
    ∃ φ : N ≃ₗ[K] (Fin n → K), ∀ x, φ (g x) = bdMat L n *ᵥ φ x

theorem Good.congr {g : N →ₗ[K] N} {g' : N' →ₗ[K] N'} (e : N ≃ₗ[K] N')
    (he : ∀ x, e (g x) = g' (e x)) (h : Good g) : Good g' := by
  obtain ⟨L, n, hL, hn, φ, hφ⟩ := h
  refine ⟨L, n, hL, hn, e.symm.trans φ, fun y => ?_⟩
  have : e.symm (g' y) = g (e.symm y) := by
    apply e.injective; rw [he]; simp
  simp [this, hφ]

theorem good_of_subsingleton [Subsingleton N] (g : N →ₗ[K] N) : Good g :=
  ⟨[], 0, by simp, rfl, LinearEquiv.ofSubsingleton N (Fin 0 → K), fun _ => Subsingleton.elim _ _⟩

/-- concatenation of coordinate vectors -/
@[expose] def appendLE (m n : ℕ) : ((Fin m → K) × (Fin n → K)) ≃ₗ[K] (Fin (m + n) → K) where
  toFun p := Fin.append p.1 p.2
  invFun y := (fun i => y (Fin.castAdd n i), fun j => y (Fin.natAdd m j))
  map_add' := by
    intro p q; ext i; refine Fin.addCases (fun i => ?_) (fun j => ?_) i <;> simp
  map_smul' := by
    intro c p; ext i; refine Fin.addCases (fun i => ?_) (fun j => ?_) i <;> simp
  left_inv := by
    intro p; exact Prod.ext (funext fun i => by simp) (funext fun j => by simp)
  right_inv := by
    intro y; ext i; refine Fin.addCases (fun i => ?_) (fun j => ?_) i <;> simp

theorem mulVec_append (L1 L2 : List (List K)) (n1 n2 : ℕ) (h1 : (L1.map List.length).sum = n1)
    (h2 : (L2.map List.length).sum = n2) (x : Fin n1 → K) (y : Fin n2 → K) :
    bdMat (L1 ++ L2) (n1 + n2) *ᵥ Fin.append x y =
      Fin.append (bdMat L1 n1 *ᵥ x) (bdMat L2 n2 *ᵥ y) := by
  subst h1 h2
  ext i
  refine Fin.addCases (fun i => ?_) (fun k => ?_) i
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_add, Fin.append_left, Fin.append_right,
      bdMat, Matrix.of_apply, Fin.val_castAdd, Fin.val_natAdd, bdEntry_append]
    have h0 : ∑ j : Fin (L2.map List.length).sum,
        (if (i : ℕ) < (L1.map List.length).sum ∧ (L1.map List.length).sum + (j : ℕ) < (L1.map List.length).sum
          then bdEntry L1 i ((L1.map List.length).sum + j)
          else if (L1.map List.length).sum ≤ (i : ℕ) ∧ (L1.map List.length).sum ≤ (L1.map List.length).sum + (j : ℕ)
            then bdEntry L2 (i - (L1.map List.length).sum) ((L1.map List.length).sum + j - (L1.map List.length).sum)
            else 0) * y j = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      have : i.1 < (L1.map List.length).sum := i.2
      rw [if_neg (by omega), if_neg (by omega), zero_mul]
    rw [h0, add_zero]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [if_pos ⟨i.2, j.2⟩]
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_add, Fin.append_left, Fin.append_right,
      bdMat, Matrix.of_apply, Fin.val_castAdd, Fin.val_natAdd, bdEntry_append]
    have h0 : ∑ j : Fin (L1.map List.length).sum,
        (if (L1.map List.length).sum + (k : ℕ) < (L1.map List.length).sum ∧ (j : ℕ) < (L1.map List.length).sum
          then bdEntry L1 ((L1.map List.length).sum + k) j
          else if (L1.map List.length).sum ≤ (L1.map List.length).sum + (k : ℕ) ∧ (L1.map List.length).sum ≤ (j : ℕ)
            then bdEntry L2 ((L1.map List.length).sum + k - (L1.map List.length).sum) (j - (L1.map List.length).sum)
            else 0) * x j = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      have : j.1 < (L1.map List.length).sum := j.2
      rw [if_neg (by omega), if_neg (by omega), zero_mul]
    rw [h0, zero_add]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hk : ¬ ((L1.map List.length).sum + (k : ℕ) < (L1.map List.length).sum ∧
        (L1.map List.length).sum + (j : ℕ) < (L1.map List.length).sum) := by omega
    rw [if_neg hk, if_pos ⟨by omega, by omega⟩]
    simp

theorem Good.prod {g : N →ₗ[K] N} {g' : N' →ₗ[K] N'} (h : Good g) (h' : Good g') :
    Good (LinearMap.prodMap g g') := by
  obtain ⟨L1, n1, hL1, hn1, φ1, hφ1⟩ := h
  obtain ⟨L2, n2, hL2, hn2, φ2, hφ2⟩ := h'
  refine ⟨L1 ++ L2, n1 + n2, ?_, by simp [hn1, hn2], (LinearEquiv.prodCongr φ1 φ2).trans (appendLE n1 n2),
    fun x => ?_⟩
  · intro c hc
    rcases List.mem_append.1 hc with hc | hc
    exacts [hL1 c hc, hL2 c hc]
  · simp [appendLE, hφ1, hφ2, mulVec_append L1 L2 n1 n2 hn1 hn2]

end Good

end CFSG.LeanEval.Ore.RCF
