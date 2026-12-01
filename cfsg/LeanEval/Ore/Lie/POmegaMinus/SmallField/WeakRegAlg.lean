module

public import LeanEval.Ore.Lie.POmegaMinus.SmallField.Levi

/-!
# Algebra of weak regularity: no nonzero alternating `B` with `B = P B Pᵀ`
-/

public section

namespace CFSG.LeanEval.Ore.OmegaMinus

open Matrix

variable {m : ℕ} {K : Type} [Field K]

theorem sum_lt_pairs (F : Fin m × Fin m → K) :
    ∑ x : Fin m × Fin m, (if x.1 < x.2 then F x else 0) = ∑ p : Pair m, F p.1 := by
  classical
  rw [← Finset.sum_filter]
  exact Finset.sum_subtype (Finset.univ.filter fun x : Fin m × Fin m => x.1 < x.2)
    (p := fun x : Fin m × Fin m => x.1 < x.2) (by simp) F

theorem sum_pairs (h : Fin m → Fin m → K) :
    ∑ k, ∑ l, h k l = ∑ p : Pair m, (h p.1.1 p.1.2 + h p.1.2 p.1.1) + ∑ k, h k k := by
  classical
  have e1 : ∑ k, ∑ l, h k l = ∑ x : Fin m × Fin m, h x.1 x.2 :=
    (Fintype.sum_prod_type' (fun a b => h a b)).symm
  have e2 : ∀ x : Fin m × Fin m, h x.1 x.2 =
      (if x.1 < x.2 then h x.1 x.2 else 0) + (if x.2 < x.1 then h x.1 x.2 else 0) +
      (if x.1 = x.2 then h x.1 x.2 else 0) := by
    intro x
    rcases lt_trichotomy x.1 x.2 with h1 | h1 | h1
    · simp [h1, not_lt.2 h1.le, h1.ne]
    · simp [h1]
    · simp [h1, not_lt.2 h1.le, h1.ne']
  rw [e1, Finset.sum_congr rfl (fun x _ => e2 x), Finset.sum_add_distrib, Finset.sum_add_distrib]
  have h1 := sum_lt_pairs (fun x => h x.1 x.2)
  have h2 : ∑ x : Fin m × Fin m, (if x.2 < x.1 then h x.1 x.2 else 0) =
      ∑ x : Fin m × Fin m, (if x.1 < x.2 then h x.2 x.1 else 0) :=
    (Equiv.sum_comp (Equiv.prodComm (Fin m) (Fin m))
      (fun x => if x.2 < x.1 then h x.1 x.2 else 0)).symm
  have h3 := sum_lt_pairs (fun x => h x.2 x.1)
  have h4 : ∑ x : Fin m × Fin m, (if x.1 = x.2 then h x.1 x.2 else 0) = ∑ k, h k k := by
    have := Fintype.sum_prod_type' (fun a b : Fin m => if a = b then h a b else 0)
    rw [this]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp
  rw [h2, h1, h3, h4, ← Finset.sum_add_distrib]

/-- An alternating matrix fixed by `B ↦ P B Pᵀ` for weakly regular `P` is zero. -/
theorem alt_eq_zero {P B : Matrix (Fin m) (Fin m) K} (hP : WeakReg P)
    (hd : ∀ i, B i i = 0) (hs : ∀ i j, B i j = - B j i) (hfix : B = P * B * Pᵀ) : B = 0 := by
  set b : Pair m → K := fun p => B p.1.1 p.1.2 with hb
  have key : (compound2 P - 1) *ᵥ b = 0 := by
    funext p
    obtain ⟨⟨i, j⟩, hij⟩ := p
    have h1 : B i j = ∑ k, ∑ l, P i k * B k l * P j l := by
      conv_lhs => rw [hfix]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
    have h2 := sum_pairs (fun k l => P i k * B k l * P j l)
    have h3 : ∀ k, P i k * B k k * P j k = 0 := fun k => by rw [hd k]; ring
    simp only [h3, Finset.sum_const_zero, add_zero] at h2
    have h4 : ∀ q : Pair m, P i q.1.1 * B q.1.1 q.1.2 * P j q.1.2 +
        P i q.1.2 * B q.1.2 q.1.1 * P j q.1.1 =
        (P i q.1.1 * P j q.1.2 - P i q.1.2 * P j q.1.1) * B q.1.1 q.1.2 := fun q => by
      rw [hs q.1.2 q.1.1]; ring
    simp only [h4] at h2
    have h5 : ((compound2 P - 1) *ᵥ b) ⟨(i, j), hij⟩ = (∑ q : Pair m, compound2 P ⟨(i, j), hij⟩ q * b q) - B i j := by
      rw [Matrix.sub_mulVec, Pi.sub_apply, Matrix.one_mulVec]; rfl
    rw [h5, h1, h2]
    simp [compound2, hb]
  have hb0 : b = 0 := Matrix.eq_zero_of_mulVec_eq_zero hP.2 key
  ext i j
  rcases lt_trichotomy i j with h | h | h
  · exact congrFun hb0 ⟨(i, j), h⟩
  · subst h; simpa using hd i
  · have := congrFun hb0 ⟨(j, i), h⟩
    simp only [hb, Pi.zero_apply] at this
    rw [hs i j, this]; simp

theorem weakReg_transpose {P : Matrix (Fin m) (Fin m) K} (hP : WeakReg P) : WeakReg Pᵀ := by
  refine ⟨?_, ?_⟩
  · have : Pᵀ - 1 = (P - 1)ᵀ := by simp [Matrix.transpose_sub]
    rw [this, Matrix.det_transpose]; exact hP.1
  · have : compound2 Pᵀ - 1 = (compound2 P - 1)ᵀ := by
      ext a b
      simp [compound2, Matrix.transpose_apply, Matrix.one_apply, eq_comm]
      ring
    rw [this, Matrix.det_transpose]; exact hP.2

end CFSG.LeanEval.Ore.OmegaMinus
