module

public import LeanEval.Ore.Lie.PSU.Three.Cell

/-!
# PSU_3: cell decomposition

The antidiagonal `Jm`, the quadratic form `Qform`, and `cell_decomp`, a decomposition of elements of `SU_3(q)` with `g₃₃ ≠ 0`-type conditions into Borel-type and Weyl factors.
-/

public section

namespace CFSG.LeanEval.Ore.SU3

open Matrix

variable {K : Type} [Field K] {σ : K →+* K} (hσσ : ∀ x, σ (σ x) = x)

theorem Jm_mul_self : (Jm : Matrix (Fin 3) (Fin 3) K) * Jm = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Jm, Matrix.mul_apply, Fin.sum_univ_three]

theorem row_id {A : GL (Fin 3) K} (hA : A ∈ SU σ (Jm : Matrix (Fin 3) (Fin 3) K)) :
    (A : Matrix (Fin 3) (Fin 3) K) * Jm * adj σ (A : Matrix (Fin 3) (Fin 3) K) = Jm := by
  have h := hA.1
  have h1 : (Jm * adj σ (A : Matrix (Fin 3) (Fin 3) K) * Jm) * (A : Matrix (Fin 3) (Fin 3) K) = 1 := by
    calc _ = Jm * (adj σ (A : Matrix (Fin 3) (Fin 3) K) * Jm * (A : Matrix (Fin 3) (Fin 3) K)) := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [h, Jm_mul_self]
  have h2 := (Matrix.mul_eq_one_comm_of_card_eq (Fin 3) (Fin 3) K rfl).mp h1
  calc (A : Matrix (Fin 3) (Fin 3) K) * Jm * adj σ (A : Matrix (Fin 3) (Fin 3) K)
      = (A : Matrix (Fin 3) (Fin 3) K) * Jm * adj σ (A : Matrix (Fin 3) (Fin 3) K) * (Jm * Jm) := by
        rw [Jm_mul_self, Matrix.mul_one]
    _ = ((A : Matrix (Fin 3) (Fin 3) K) * (Jm * adj σ (A : Matrix (Fin 3) (Fin 3) K) * Jm)) * Jm := by
        simp only [Matrix.mul_assoc]
    _ = Jm := by rw [h2, Matrix.one_mul]

include hσσ in
theorem Qform {X : GL (Fin 3) K} (hX : X ∈ SU σ (Jm : Matrix (Fin 3) (Fin 3) K))
    (h0 : (X : Matrix (Fin 3) (Fin 3) K) 2 0 = 0) (h1 : (X : Matrix (Fin 3) (Fin 3) K) 2 1 = 0)
    (h2 : (X : Matrix (Fin 3) (Fin 3) K) 2 2 = 1) :
    ∃ a b, Valid σ a b ∧ X = uG σ a b := by
  have hr := row_id hX
  have hd := hX.2
  have e := fun i j => congrFun (congrFun hr i) j
  have e20 := e 2 0
  have e00 := e 0 0
  have e01 := e 0 1
  have e21 := e 2 1
  simp [Matrix.mul_apply, Fin.sum_univ_three, adj, Jm, h0, h1, h2] at e20 e00 e01 e21
  simp [Matrix.det_fin_three, h0, h1, h2] at hd
  have x00 : (X : Matrix (Fin 3) (Fin 3) K) 0 0 = 1 := by
    have := congrArg σ e20; simpa [hσσ] using this
  have x10 : (X : Matrix (Fin 3) (Fin 3) K) 1 0 = 0 := by
    have := congrArg σ e21; simpa [hσσ] using this
  have x11 : (X : Matrix (Fin 3) (Fin 3) K) 1 1 = 1 := by
    rw [x00, x10] at hd; simpa using hd
  rw [x10, x11, x00] at e01
  rw [x00] at e00
  simp only [map_one] at e00
  have x12 : (X : Matrix (Fin 3) (Fin 3) K) 1 2 = -σ ((X : Matrix (Fin 3) (Fin 3) K) 0 1) := by
    have := congrArg σ e01
    simp [hσσ] at this
    linear_combination this
  refine ⟨(X : Matrix (Fin 3) (Fin 3) K) 0 1, (X : Matrix (Fin 3) (Fin 3) K) 0 2, ?_, ?_⟩
  · show _ + σ _ + _ = 0
    linear_combination e00
  · apply Units.ext
    change (X : Matrix (Fin 3) (Fin 3) K) = uM σ _ _
    ext i j
    fin_cases i <;> fin_cases j <;> simp [uM, x00, x10, x11, x12, h0, h1, h2]

include hσσ in
theorem cell_decomp {M : GL (Fin 3) K} (hM : M ∈ SU σ (Jm : Matrix (Fin 3) (Fin 3) K))
    (h33 : (M : Matrix (Fin 3) (Fin 3) K) 2 2 = 1) :
    ∃ x ∈ Qsub σ hσσ, ∃ y ∈ Qsub σ hσσ, M = x * (wG * y * wG) := by
  have hr := row_id hM
  have e22 := congrFun (congrFun hr 2) 2
  simp [Matrix.mul_apply, Fin.sum_univ_three, adj, Jm, h33] at e22
  have hv : Valid σ (-(M : Matrix (Fin 3) (Fin 3) K) 2 1) ((M : Matrix (Fin 3) (Fin 3) K) 2 0) := by
    show _ + σ _ + _ = 0
    simp only [map_neg]
    linear_combination e22
  set y := uG σ (-(M : Matrix (Fin 3) (Fin 3) K) 2 1) ((M : Matrix (Fin 3) (Fin 3) K) 2 0) with hy
  have hyQ : y ∈ Qsub σ hσσ := uG_mem_Q hσσ hv
  set z := wG * y * wG with hz
  have hzS : z ∈ SU σ (Jm : Matrix (Fin 3) (Fin 3) K) :=
    (SU σ Jm).mul_mem ((SU σ Jm).mul_mem (wG_mem hσσ) (Q_le_SU hσσ hyQ)) (wG_mem hσσ)
  have hzrow : ∀ j, (z : Matrix (Fin 3) (Fin 3) K) 2 j = (M : Matrix (Fin 3) (Fin 3) K) 2 j := by
    intro j
    change (wM * uM σ _ _ * wM : Matrix (Fin 3) (Fin 3) K) 2 j = _
    fin_cases j <;> simp [wM, uM, Matrix.mul_apply, Fin.sum_univ_three, h33]
  set x := M * z⁻¹ with hx
  have hxS : x ∈ SU σ (Jm : Matrix (Fin 3) (Fin 3) K) :=
    (SU σ Jm).mul_mem hM ((SU σ Jm).inv_mem hzS)
  have hxrow : ∀ j, (x : Matrix (Fin 3) (Fin 3) K) 2 j = (1 : Matrix (Fin 3) (Fin 3) K) 2 j := by
    intro j
    have : (z : Matrix (Fin 3) (Fin 3) K) * ((z⁻¹ : GL (Fin 3) K) : Matrix (Fin 3) (Fin 3) K) = 1 := by
      rw [← Units.val_mul]; simp
    have h2 := congrFun (congrFun this 2) j
    rw [Matrix.mul_apply] at h2
    change (((M * z⁻¹ : GL (Fin 3) K)) : Matrix (Fin 3) (Fin 3) K) 2 j = _
    rw [Units.val_mul, Matrix.mul_apply, ← h2]
    exact Finset.sum_congr rfl (fun k _ => by rw [hzrow k])
  obtain ⟨a, b, hab, hxe⟩ := Qform hσσ hxS (by simpa using hxrow 0) (by simpa using hxrow 1)
    (by simpa using hxrow 2)
  refine ⟨x, ?_, y, hyQ, ?_⟩
  · rw [hxe]; exact uG_mem_Q hσσ hab
  · change M = x * z
    rw [hx, inv_mul_cancel_right]

end CFSG.LeanEval.Ore.SU3
