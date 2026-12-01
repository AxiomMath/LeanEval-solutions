module

public import LeanEval.Ore.Lie.POmegaOdd.Zgrp

/-!
# Pivot existence: the elementary core (conjugation by `E(e₁,w)` and pivot formulas)
-/

public section

namespace CFSG.LeanEval.Ore

open CFSG.Open Matrix

variable {K : Type} [Field K] {n : ℕ}

theorem Q_e1 : StatedQuadOdd (n + 1) K (e1 n) = 0 := by
  simp [StatedQuadOdd, e1, Pi.single_apply]

theorem Q_f1 : StatedQuadOdd (n + 1) K (f1 n) = 0 := by
  simp [StatedQuadOdd, f1, Pi.single_apply]

theorem Bf_e1_left (w : Ix (n + 1) → K) : Bf (e1 n) w = w (.inr (.inl 0)) := by
  rw [Bf_comm, Bf_e1_right]

theorem Bf_f1_left (w : Ix (n + 1) → K) : Bf (f1 n) w = w (.inl 0) := by
  rw [Bf_comm, Bf_f1_right]

theorem Bf_e1_f1 : Bf (e1 n : Ix (n + 1) → K) (f1 n) = 1 := by
  rw [Bf_e1_left]; simp [f1]

theorem Bf_e1_e1 : Bf (e1 n : Ix (n + 1) → K) (e1 n) = 0 := by
  rw [Bf_e1_left]; simp [e1]

theorem Bf_f1_f1 : Bf (f1 n : Ix (n + 1) → K) (f1 n) = 0 := by
  rw [Bf_f1_left]; simp [f1]

/-- The pivot of `g` seen through `h`. -/
@[expose] def pivotVal (g h : GL (Ix (n + 1)) K) : K :=
  Bf (act g (act h (e1 n))) (act h (f1 n))

theorem pivot_conj {g h : GL (Ix (n + 1)) K} (hh : h ∈ IsoGrp (StatedQuadOdd (n + 1) K)) :
    Bf (act (h⁻¹ * g * h⁻¹⁻¹) (e1 n)) (f1 n) = pivotVal g h := by
  have hi : h⁻¹ ∈ IsoGrp (StatedQuadOdd (n + 1) K) := Subgroup.inv_mem _ hh
  unfold pivotVal
  rw [inv_inv, act_mul, act_mul]
  conv_lhs => rw [← act_inv_act h (f1 n)]
  exact Bf_act_of_mem hi _ _

theorem pivotVal_one (g : GL (Ix (n + 1)) K) :
    pivotVal g 1 = Bf (act g (e1 n)) (f1 n) := by
  simp [pivotVal, act_one]

/-- Pivot after conjugating through `E(e₁,w)`, `w ⟂ e₁, f₁`. -/
theorem pivotVal_eich (g : GL (Ix (n + 1)) K) (w : Ix (n + 1) → K)
    (hw1 : w (.inl 0) = 0) (hw2 : w (.inr (.inl 0)) = 0) :
    pivotVal g (eichGL (e1 n) w Q_e1 (by rw [Bf_e1_left, hw2])) =
      Bf (act g (e1 n)) (f1 n) + Bf (act g (e1 n)) w -
        StatedQuadOdd (n + 1) K w * Bf (act g (e1 n)) (e1 n) := by
  unfold pivotVal
  rw [act_eichGL, act_eichGL]
  have h1 : eichFun (e1 n) w (e1 n) = e1 n := by
    unfold eichFun
    rw [Bf_e1_e1, Bf_e1_left, hw2]; simp
  have h2 : eichFun (e1 n) w (f1 n) = f1 n + w - StatedQuadOdd (n + 1) K w • e1 n := by
    unfold eichFun
    rw [Bf_comm (f1 n) (e1 n), Bf_e1_f1, Bf_f1_left, hw1]
    simp
  rw [h1, h2]
  simp only [Bf_add_right, Bf_sub_right, Bf_smul_right]

theorem eich_mem_iso (w : Ix (n + 1) → K) (hw2 : w (.inr (.inl 0)) = 0) :
    eichGL (e1 n) w Q_e1 (by rw [Bf_e1_left, hw2]) ∈ IsoGrp (StatedQuadOdd (n + 1) K) :=
  eichGL_mem_iso _ _ _ _


/-- The vector with `e_k`-coefficient `s`, `f_k`-coefficient `t`, `z`-coefficient `u`. -/
@[expose] def vec3 (k : Fin (n + 1)) (s t u : K) : Ix (n + 1) → K
  | .inl i => if i = k then s else 0
  | .inr (.inl i) => if i = k then t else 0
  | .inr (.inr ()) => u

theorem Q_vec3 (k : Fin (n + 1)) (s t u : K) :
    StatedQuadOdd (n + 1) K (vec3 k s t u) = s * t + u ^ 2 := by
  unfold StatedQuadOdd vec3
  have : ∀ i : Fin (n + 1), (if i = k then s else 0) * (if i = k then t else 0) =
      if i = k then s * t else 0 := fun i => by split_ifs <;> simp
  simp only [this, Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem Bf_vec3 (a : Ix (n + 1) → K) (k : Fin (n + 1)) (s t u : K) :
    Bf a (vec3 k s t u) = a (.inl k) * t + a (.inr (.inl k)) * s + 2 * (a (.inr (.inr ())) * u) := by
  unfold Bf vec3
  have : ∀ i : Fin (n + 1), (a (.inl i) * (if i = k then t else 0) +
      a (.inr (.inl i)) * (if i = k then s else 0)) =
      if i = k then a (.inl k) * t + a (.inr (.inl k)) * s else 0 := fun i => by
    split_ifs with h <;> simp [h]
  simp only [this, Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- Solving the pivot equation by an `E(e₁, vec3 k s t u)`. -/
theorem exists_pivot_of_vec3 {g : GL (Ix (n + 1)) K} (k : Fin (n + 1)) (s t u : K)
    (hk : k ≠ 0 ∨ (s = 0 ∧ t = 0))
    (heq : Bf (act g (e1 n)) (f1 n) + (act g (e1 n) (.inl k) * t +
        act g (e1 n) (.inr (.inl k)) * s + 2 * (act g (e1 n) (.inr (.inr ())) * u)) -
        (s * t + u ^ 2) * Bf (act g (e1 n)) (e1 n) = 1) :
    ∃ h ∈ IsoGrp (StatedQuadOdd (n + 1) K), pivotVal g h = 1 := by
  have h1 : vec3 k s t u (.inl 0) = 0 := by
    unfold vec3
    rcases hk with hk | ⟨rfl, rfl⟩
    · simp [Ne.symm hk]
    · simp
  have h2 : vec3 k s t u (.inr (.inl 0)) = 0 := by
    unfold vec3
    rcases hk with hk | ⟨rfl, rfl⟩
    · simp [Ne.symm hk]
    · simp
  refine ⟨_, eich_mem_iso (vec3 k s t u) h2, ?_⟩
  rw [pivotVal_eich g _ h1 h2, Bf_vec3, Q_vec3]
  exact heq

end CFSG.LeanEval.Ore
